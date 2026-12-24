# rattle-it

**Give it a Python function. Get a [Rattle](https://github.com/anthropics/rattle) port whose contract is the whole function.**

> [!WARNING]
> Early work. The models are checked by AnTT, Rattle's proof checker. **No port has been through the Rattle compiler yet**, so no port here is proved. Every report says so. Unofficial, and not affiliated with Anthropic.

A proof is only as good as its contract. This contract for `x // y` can be proved, and a port that always returns 0 meets it:

```
ensures { result ≤ x }
```

rattle-it doesn't guess properties. It reads the source and writes down what the function computes, as mathematics, so only the right answer meets the contract:

```
ensures { result ≡ specs.div_model x y }
```

## Try it

It needs Python 3.11 and has no dependencies. `rustc` is optional.

```sh
pip install .
rattle-it scan examples/everyday.py
rattle-it port examples/everyday.py::adler32
```

From this loop

```python
def adler32(data: bytes) -> int:
    a = 1
    b = 0
    for byte in data:
        a = (a + byte) % MOD_ADLER
        b = (b + a) % MOD_ADLER
    return (b << 16) | a
```

it writes the model (`specs/Lib.antt`), the port (`src/lib.rt`), the loop's invariant (`proofs/Invariants.antt`), the Bazel files, and `evidence.json`. The [result](examples/adler32_rt) is in this repository.

```antt
adler32_loop a b [] = bit_or (b * 65536) a
adler32_loop a b (byte ∷ rest) = adler32_loop ((a + byte) % 65521) ((b + ((a + byte) % 65521)) % 65521) rest
```

The model takes one step where the loop takes one turn. So the invariant, "what is left to compute hasn't changed", is kept by unfolding the model once, with no induction.

## What is checked

| Claim | How | Covers |
|---|---|---|
| model = original | Both run on the same inputs | Every input if there are at most 65,536, else a sample |
| the model's text = original | AnTT's kernel computes the answers, and has to refuse a wrong one | Up to 60 inputs |
| port = original | `rustc` compiles the port's body with overflow checks | The same inputs as the first |
| **port = model** | **Rattle's proof** | **Every input. Not run yet.** |

Python has no formal semantics here, so "model = original" is always a test, unless the inputs are few enough to try them all.

To use AnTT, build it from Rattle's repository (`cargo build --release -p antt`, about 15 minutes) and pass `--antt PATH/target/release/antt`. With `--antt-volume NAME`, it runs in Docker from a volume that holds the checkout as `rattle/`.

## What it can port

Functions over `u8` to `u64`, `bool`, `bytes` and lists of those integers, with `if`, `min`, `max`, `len`, arithmetic, bit operations, and one `for x in xs` loop. A plain `int` counts as `u32`, unless you pass `--int` or `--types x=u8`.

It refuses the rest and says why:

```text
no   div     line 31: `y` may be 0 here, where Python raises; check it first, or state it with --requires "y != 0"
no   change  line 91: `paid - price` may be negative; compare the two sides first, or state it with --requires "price <= paid"
```

Python's integers never overflow and Rattle's words do. An analysis of ranges picks a word that every step fits in, or refuses. If a total grows with the list, the contract gets a limit on the length, and the report shows it.

Not yet: `while`, `return` in a loop, nested loops, negative numbers, strings, floats, classes.

## Safety

`port` runs the file that you give it, as importing it would. Only use it on code that you trust. Rattle itself is a research preview with [known holes](https://github.com/anthropics/rattle/blob/main/rattle/docs/THREAT_MODEL.md).

## Tests

```sh
PYTHONPATH=src:tests python -m unittest discover tests
```

The fuzz test writes random functions and compares the original, the model and the port. Set `RATTLE_IT_ANTT_VOLUME` or `RATTLE_IT_ANTT` to include AnTT, and `RATTLE_IT_SEED` for other functions.

The research behind this is in [docs/ARASTIRMA.md](docs/ARASTIRMA.md) (Turkish).
