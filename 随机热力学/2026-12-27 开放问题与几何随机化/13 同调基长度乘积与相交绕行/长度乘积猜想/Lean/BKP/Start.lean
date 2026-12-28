module

/-!
# 第一眼看 Lean

在 VS Code 里打开这个文件。把光标放进下面证明的不同位置，观察右侧的 Lean Infoview。
如果没出现，按 Ctrl+Shift+P，搜索 Lean 4: Toggle Infoview。

这里用原稿第 5 节的真实一步认识 Lean。切开 k 条双侧缝和 l 条单侧缝以后，
剩余曲面有 q 个同调方向。原曲面的方向总数为 b，所以 q + l + 2 k = b。
最后一次估计里，有一项 2 l + q。只需知道这项至多为 2 b。

在 by 后的第一行，左边的 h 是已知的秩等式，右侧 ⊢ 后面是还要证明的命题。
omega 会检查自然数与整数的线性算术。最后一行通过后，目标将全部消失。
-/

public section

namespace BKP

/-- 原稿式 (14) 后的计数界。秩等式在此作为输入，来自几何上的切开与封帽。 -/
theorem remaining_count {q l k b : Nat} (h : q + l + 2 * k = b) :
    2 * l + q ≤ 2 * b := by
  have hsmall : q + l ≤ b := by
    rw [← h]
    exact Nat.le_add_right _ _
  omega

/-- 缝穿过曲面须配两条基曲线，单侧圈只占一个方向。 -/
theorem pair_count {q l k b : Nat} (h : q + l + 2 * k = b) :
    2 * k + l ≤ b := by
  omega

end BKP
