from math import tau
import unittest

from memory import increment, run, returns_with_memory
from n import Hurwitz
from returns import prove_return
from symbols import γ


class TurnCounter(unittest.TestCase):
    def test_successive_runs_add_to_existing_memory(self):
        memory = bytearray(1)
        self.assertEqual(list(run(γ(), memory, until=tau/2)), [])
        self.assertEqual(list(run(γ(), memory, until=2*tau)), [1,2])
        self.assertEqual(list(run(γ(), memory, until=3*tau)), [3,4,5])
        self.assertEqual(memory, bytearray([5]))

    def test_carries_without_wrapping(self):
        memory = bytearray([254])
        self.assertEqual(list(run(γ(), memory, until=3*tau)), [255,256,257])
        self.assertEqual(memory, bytearray([1,1]))
        for width in (2, 8, 32):
            memory = bytearray([255])*width
            increment(memory)
            self.assertEqual(memory, bytearray(width) + b'\x01')

    def test_run_and_return_agree_in_both_directions(self):
        for rate in (-1, 1):
            body = γ(Hurwitz(rate, -1, 0, -1), E=2)
            once = prove_return(body)
            memory = bytearray([10])
            observed = list(run(body, memory, until=2*tau))
            self.assertEqual(observed, [11,12,13,14])
            for n, value in enumerate(observed, start=1):
                proof = once.repeat(n)
                self.assertFalse(returns_with_memory(proof, body))
                self.assertTrue(returns_with_memory(proof, body, increase=value-10))

    def test_stopped_clock_keeps_the_count(self):
        memory = bytearray([9])
        body = γ(Hurwitz(0,-1,0,-1))
        self.assertEqual(list(run(body,memory)), [])
        self.assertEqual(memory[0],9)
        self.assertTrue(returns_with_memory(prove_return(body), body))

    def test_correct_count_alone_does_not_prove_return(self):
        proof = prove_return(γ()).repeat(2)
        self.assertFalse(returns_with_memory(proof, γ(E=3), increase=2))
