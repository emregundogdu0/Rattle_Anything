"""`while` loops for `rattle-it port`. Each has to end by what its condition says."""


def digit_sum(n: int) -> int:
    total = 0
    while n > 0:
        total += n % 10
        n //= 10
    return total


def count_ones(n: int) -> int:
    ones = 0
    while n:
        n &= n - 1
        ones += 1
    return ones


def mod_pow(base: int, exponent: int, modulus: int) -> int:
    if modulus == 0:
        return 0
    result = 1 % modulus
    base %= modulus
    while exponent > 0:
        if exponent % 2 == 1:
            result = result * base % modulus
        base = base * base % modulus
        exponent >>= 1
    return result


def square_root(n: int) -> int:
    low, high = 0, min(n, 65535)
    while low < high:
        middle = (low + high + 1) // 2
        if middle * middle <= n:
            low = middle
        else:
            high = middle - 1
    return low
