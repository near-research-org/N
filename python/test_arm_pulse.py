from array import array
import unittest
from unittest.mock import patch

from arm_reference import arm_reference, increment_word, supported


class PulseTest(unittest.TestCase):
    def check_pulse(self):
        words = array('Q', [77, (1 << 64) - 1, 88])
        self.assertEqual(increment_word(words, 1), 0)
        self.assertEqual(increment_word(words, 1), 1)
        self.assertEqual(list(words), [77, 1, 88])
        words.append(99)

    @unittest.skipUnless(supported(), 'Requires Apple ARM64 and clang')
    def test_native(self):
        self.check_pulse()
        self.assertEqual(arm_reference([1, 1, 0]), 2)

    @patch('arm_reference.supported', return_value=False)
    def test_python(self, _):
        self.check_pulse()

    def test_buffer_and_index_validation(self):
        words = array('Q', [1, 2, 3])
        for index in (-1, 3):
            with self.assertRaises(IndexError):
                increment_word(words, index)
        for invalid in (memoryview(words).toreadonly(), memoryview(words)[::2], array('I', [1])):
            with self.assertRaises(TypeError):
                increment_word(invalid, 0)
        with self.assertRaises(ValueError):
            increment_word(memoryview(words).cast('B')[1:9].cast('Q'), 0)
        self.assertEqual(list(words), [1, 2, 3])
