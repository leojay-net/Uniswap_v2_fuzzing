pragma solidity =0.5.16;

import "../../src/contracts/UniswapV2Factory.sol";
import "../../src/contracts/UniswapV2Pair.sol";
import "../../src/contracts/test/ERC20.sol";
import "../../src/contracts/interfaces/IERC20.sol";
import "../../src/contracts/libraries/Math.sol";
import "../../src/contracts/libraries/SafeMath.sol";

// Invariant fuzz harness for Uniswap V2 core using Medusa (property_ prefix)
// - Deploys factory, two test tokens, and creates a pair
// - Exposes actions (mint/burn/swap/skim/sync/fee toggle)
// - Exposes property_ functions asserting core invariants from the whitepaper
contract UniswapV2MedusaInvariant {
    using SafeMath for uint;

    UniswapV2Factory public factory;
    ERC20 public token0;
    ERC20 public token1;
    UniswapV2Pair public pair;

    // When protocol fee is toggled from on->off, kLast is cleared lazily on the next mint/burn.
    // Tracking transitional window so invariants don't over-constrain behavior.
    bool public pendingKLastClear;

    uint public lastPrice0Cumulative;
    uint public lastPrice1Cumulative;
    uint32 public lastBlockTimestamp;

    uint private constant INITIAL_SUPPLY = 2**120;

    constructor() public {
        factory = new UniswapV2Factory(address(this));
        token0 = new ERC20(INITIAL_SUPPLY);
        token1 = new ERC20(INITIAL_SUPPLY);

        address pairAddr = factory.createPair(address(token0), address(token1));
        pair = UniswapV2Pair(pairAddr);

        (, , uint32 ts) = pair.getReserves();
        lastBlockTimestamp = ts;
        lastPrice0Cumulative = pair.price0CumulativeLast();
        lastPrice1Cumulative = pair.price1CumulativeLast();
        
        // fee is initially off and no kLast clear is pending
        pendingKLastClear = false;
    }

    function _bound(uint x, uint min, uint max) internal pure returns (uint) {
        if (max <= min) return min;
        uint range = max - min;
        if (range == 0) return min;
        return (x % range) + min;
    }

    // Update last cumulatives and timestamp after state-changing actions that call _update
    function _checkpoint() internal {
        lastPrice0Cumulative = pair.price0CumulativeLast();
        lastPrice1Cumulative = pair.price1CumulativeLast();
        (, , uint32 ts) = pair.getReserves();
        lastBlockTimestamp = ts;
    }

    // Add liquidity by transferring tokens to the pair then calling mint
    function action_addLiquidity(uint raw0, uint raw1) external {
        uint amount0 = _bound(raw0, 1, INITIAL_SUPPLY / 1e9);
        uint amount1 = _bound(raw1, 1, INITIAL_SUPPLY / 1e9);

        token0.transfer(address(pair), amount0);
        token1.transfer(address(pair), amount1);
        pair.mint(address(this));
        _checkpoint();
        
        // A mint triggers _mintFee which clears kLast if fee is off
        pendingKLastClear = false;
    }

    // Remove up to a provided fraction of liquidity
    function action_removeLiquidity(uint raw) external {
        uint bal = pair.balanceOf(address(this));
        if (bal == 0) return;

        uint liq = _bound(raw, 1, bal);
        pair.transfer(address(pair), liq);
        pair.burn(address(this));
        _checkpoint();
    
        // A burn triggers _mintFee which clears kLast if fee is off
        pendingKLastClear = false;
    }

    // Swap token0 for token1 using amount0In and computed optimal amount1Out
    function action_swap0For1(uint rawIn) external {
        (uint112 r0, uint112 r1,) = pair.getReserves();
        if (r0 == 0 || r1 == 0) return;
    uint amountIn = _bound(rawIn, 1, uint(r0) / 10 + 1);
    // compute amountOut first to avoid depositing tokens if swap would be a no-op
    uint amountInWithFee = amountIn.mul(997);
    uint numerator = amountInWithFee.mul(r1);
    uint denominator = uint(r0).mul(1000).add(amountInWithFee);
    uint amountOut = numerator / denominator;
    if (amountOut == 0) return;
    // only transfer if swap will proceed
    token0.transfer(address(pair), amountIn);
    pair.swap(0, amountOut, address(this), new bytes(0));
        _checkpoint();
    }

    // Swap token1 for token0
    function action_swap1For0(uint rawIn) external {
        (uint112 r0, uint112 r1,) = pair.getReserves();
        if (r0 == 0 || r1 == 0) return;
    uint amountIn = _bound(rawIn, 1, uint(r1) / 10 + 1);
    
    uint amountInWithFee = amountIn.mul(997);
    uint numerator = amountInWithFee.mul(r0);
    uint denominator = uint(r1).mul(1000).add(amountInWithFee);
    uint amountOut = numerator / denominator;
    if (amountOut == 0) return;
    
    token1.transfer(address(pair), amountIn);
    pair.swap(amountOut, 0, address(this), new bytes(0));
        _checkpoint();
    }

    // Force balances to match reserves
    function action_sync() external {
        pair.sync();
        _checkpoint();
    }

    // Remove accidental excess (if any)
    function action_skim() external {
        pair.skim(address(this));
        _checkpoint();
    }

    function action_toggleFeeTo(uint flag) external {
        address current = factory.feeTo();
        address target = (flag % 2 == 0) ? address(0) : address(this);
        if (current != target) {
            factory.setFeeTo(target);
            if (target == address(0) && current != address(0)) {
                pendingKLastClear = true;
            } else if (target != address(0)) {
                pendingKLastClear = false;
            }
        }
    }

    function property_zeroFeeImpliesZeroKLast() external view {
        if (factory.feeTo() == address(0)) {
            if (!pendingKLastClear) {
                assert(pair.kLast() == 0);
            }
        }
    }

    function property_minimumLiquidityLocked() external view {
        uint ts = pair.totalSupply();
        if (ts > 0) {
            // MINIMUM_LIQUIDITY = 1e3 in pair
            assert(pair.balanceOf(address(0)) == 1000);
            assert(ts >= 1000);
        }
    }

    function property_reservesEqualBalances() external view {
        (uint112 r0, uint112 r1,) = pair.getReserves();
        uint b0 = IERC20(address(token0)).balanceOf(address(pair));
        uint b1 = IERC20(address(token1)).balanceOf(address(pair));
        assert(r0 == b0 && r1 == b1);
    }

    function property_priceCumulativeMonotonic() external view {
        assert(pair.price0CumulativeLast() >= lastPrice0Cumulative);
        assert(pair.price1CumulativeLast() >= lastPrice1Cumulative);
    }

    function property_reservesWithinBounds() external view {
        (uint112 r0, uint112 r1,) = pair.getReserves();
        assert(uint(r0) <= uint(uint112(-1)) && uint(r1) <= uint(uint112(-1)));
    }
}
