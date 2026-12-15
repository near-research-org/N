// Independent reference only. x0 points to words, x1 is the input count.
.text
.p2align 2
.globl _spin_reference
_spin_reference:
    mov     x2, #0
    mov     x3, x1
1:
    ldr     x4, [x0], #8
    add     x2, x2, x4
    subs    x3, x3, #1
    b.ne    1b
    cmp     x1, #3
    b.eq    2f
    cmp     x2, #15
    cset    x2, hi
2:
    mov     x0, x2
    ret

// x0 points to one writable uint64. Return the stored value.
.p2align 2
.globl _increment_word
_increment_word:
    ldr     x1, [x0]
    add     x1, x1, #1
    str     x1, [x0]
    mov     x0, x1
    ret
