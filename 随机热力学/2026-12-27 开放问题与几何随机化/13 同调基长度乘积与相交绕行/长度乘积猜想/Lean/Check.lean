import BKP
import Lean.Util.CollectAxioms

/-! 以下是本项目实际已证的声明。编译本文件会列出它们各自使用的基础公理。 -/
#print axioms BKP.remaining_count
#print axioms BKP.harmonic_le_L
#print axioms BKP.log_conversion
#print axioms BKP.cap_area
#print axioms BKP.cap_weight
#print axioms BKP.graph_budget
#print axioms BKP.connector_tolerance
#print axioms BKP.pay_connectors
#print axioms BKP.preserve_product
#print axioms BKP.pair_sum_bound
#print axioms BKP.assembly_normalized
#print axioms BKP.restore_area
#print axioms BKP.Singular.free_homotopy
#print axioms BKP.Singular.join
#print axioms BKP.claim_implies_bkp
#print axioms BKP.riemannian_intrinsic
#print axioms BKP.packing_onto
#print axioms BKP.Graph.Multi.weighted_cycle_basis
#print axioms BKP.Graph.Multi.realized_sum_basis
#print axioms BKP.core_from_balls
#print axioms BKP.Lattice.laminar_totallyUnimodular
#print axioms BKP.Lattice.crossing_basis_obstruction
#print axioms BKP.Lattice.certificate_integral_classes
#print axioms BKP.Lattice.certificate_modTwo_classes
#print axioms BKP.Lattice.basis_product_of_blocks
#print axioms BKP.Tree.tree_from_surface_data

/-! 遍历由 BKP 各模块导出的声明，逐项检查公理。若出现占位证明或额外的几何
公理，这一步会报错，命令行也会以非零状态退出。 -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  for h : i in [:env.header.moduleNames.size] do
    if (`BKP).isPrefixOf env.header.moduleNames[i] then
      for ci in env.header.moduleData[i]!.constants do
        let nm := ci.name
        total := total + 1
        if ci.isTheorem then theorems := theorems + 1
        for ax in ← collectAxioms nm do
          unless allowed.contains ax do
            throwError "{nm} depends on {ax}"
  if theorems = 0 then throwError "BKP not loaded"
  logInfo m!"BKP: {total} declarations checked, including {theorems} theorem declarations."
