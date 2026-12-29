// apple arm64. one 128-bit vector per cell, one alternative future per bit.
// x0 is a 64x64 vector grid. w1 counts down the age, determining the phase.
// q0..q3 hold nw, ne, sw, se. q4..q7 receive the same four corners.
// all registers are caller-saved. no memory other than the board is used.
.text
.macro update_tile
    eor3 v4.16b, v1.16b, v2.16b, v3.16b
    eor3 v5.16b, v0.16b, v2.16b, v3.16b
    eor3 v6.16b, v0.16b, v1.16b, v3.16b
    eor3 v7.16b, v0.16b, v1.16b, v2.16b
    and  v0.16b, v5.16b, v6.16b
    eor  v4.16b, v4.16b, v0.16b
.endm

.p2align 4
.globl _evolve
_evolve:
    cbz  w1, Ldone
    add  x5, x0, #16, lsl #12       // one beyond the 64 KiB board
Llayer:
    and  x6, x1, #1
    add  x2, x0, x6, lsl #10        // start at row zero or row one
    mov  w4, #32
Lrow:
    add  x3, x2, #1024
    cmp  x3, x5
    csel x3, x0, x3, eq              // row 63 pairs with row 0
    mov  w7, #32
    mov  x9, x2
    mov  x10, x3
    cbz  x6, Ltiles

    // handle the horizontal seam on odd layers. then process columns 1..62.
    ldr  q0, [x2, #1008]
    ldr  q1, [x2]
    ldr  q2, [x3, #1008]
    ldr  q3, [x3]
    update_tile
    str  q4, [x2, #1008]
    str  q5, [x9], #16
    str  q6, [x3, #1008]
    str  q7, [x10], #16
    mov  w7, #31
.p2align 4
Ltiles:
    ldp  q0, q1, [x9]
    ldp  q2, q3, [x10]
    update_tile
    stp  q4, q5, [x9], #32
    stp  q6, q7, [x10], #32
    subs w7, w7, #1
    b.ne Ltiles
    add  x2, x2, #2048
    subs w4, w4, #1
    b.ne Lrow
    subs w1, w1, #1
    b.ne Llayer
Ldone:
    ret
