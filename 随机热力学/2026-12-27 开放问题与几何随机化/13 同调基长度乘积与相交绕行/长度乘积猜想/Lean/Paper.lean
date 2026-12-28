import BKP
import Lean.Util.CollectAxioms
open Lean Elab Command

/-!
# 展开稿的证明目录

按 TeX 标签列出定理 1、推论 2、引理 3–23（含命题 15），以及未编号的证明。
在工程根目录运行 lake env lean Paper.lean。每组输出实际声明、所属模块、源码行号与类型。
检查声明是有证明项的定理，核对公理。对中间结果还排除对最终结论的依赖。
标签与自然语言的对应由读者核对。全库遍历、源码覆盖和总定理依赖见 Audit.lean。
-/

set_option maxHeartbeats 0 in
run_cmd do
  let groups : List (String × List Name) := [
    ("thm:main", [
      ``BKP.Original.product_by_speed,
      ``BKP.Original.geometric_product,
      ``BKP.Statement.product,
      ``BKP.Original.all_ranks,
      ``BKP.Original.log_bound,
      ``BKP.Original.exact_range,
      ``BKP.Original.printed_false]),
    ("cor:pair", [
      ``BKP.Original.pair_by_speed,
      ``BKP.Original.geometric_3_9,
      ``BKP.Original.geometric_pair,
      ``BKP.Original.conjecture_3_9,
      ``BKP.Statement.pair]),
    ("lem:graph", [
      ``BKP.Graph.Multi.weighted_cycle_basis,
      ``BKP.PaperTree.Forest.spanning,
      ``BKP.PaperTree.short_cycle,
      ``BKP.PaperTree.payment]),
    ("lem:tree", [
      ``BKP.PaperTree.weighted_tree,
      ``BKP.PaperTree.refinedCost_eq,
      ``BKP.PaperTree.expectation,
      ``BKP.PaperTree.shortest_distance,
      ``BKP.PaperTree.all_legs]),
    ("lem:approx", [
      ``BKP.Coarea.Smoothing.smooth_above,
      ``BKP.Coarea.Smoothing.tree_distances,
      ``BKP.Sard.scalar,
      ``BKP.Sard.pair,
      ``BKP.Sard.finite_pair,
      ``BKP.Coarea.smooth_weighted]),
    ("lem:min", [
      ``BKP.PaperSurface.attained_mod_two,
      ``BKP.PaperSurface.attained_integer,
      ``BKP.PaperSurface.shorten_all,
      ``BKP.surface_shortest_sum,
      ``BKP.surface_shortest_product,
      ``BKP.geodesic_minimizer]),
    ("lem:halves", [
      ``BKP.PaperSurface.halves,
      ``BKP.Pair.sum_basis_halves,
      ``BKP.Pair.product_basis_halves]),
    ("lem:ball", [
      ``BKP.PaperSurface.ball,
      ``BKP.Ball.area_of_diagonal,
      ``BKP.Coarea.Smoothing.ball_distance]),
    ("lem:net", [
      ``BKP.PaperSurface.surface_graph,
      ``BKP.Ball.core_of_diagonal]),
    ("lem:segments", [
      ``BKP.PaperSurface.surface_segments,
      ``BKP.Segments.embedded_core_from_balls]),
    ("lem:simple", [
      ``BKP.Rounding.surface_simple_loops,
      ``BKP.Rounding.SmoothSimple.embedding,
      ``BKP.Rounding.SmoothSimple.velocity_ne_zero,
      ``BKP.Seam.short_simple]),
    ("lem:trans", [
      ``BKP.PaperSurface.relative_approximation,
      ``BKP.PaperSurface.finite_contacts,
      ``BKP.Contact.approximate_loop]),
    ("lem:cut", [
      ``BKP.PaperSurface.cut,
      ``BKP.PaperSurface.cap_kernel,
      ``BKP.PaperSurface.interior_bijective,
      ``BKP.PaperSurface.boundary_component,
      ``BKP.PaperSurface.boundary_chart]),
    ("lem:lift", [
      ``BKP.PaperSurface.lift,
      ``BKP.PaperSurface.rim_projection,
      ``BKP.Tree.Paired.Caps.Rims.replace,
      ``BKP.Tube.System.inward_bound]),
    ("prop:core", [
      ``BKP.PaperSurface.core,
      ``BKP.PaperSurface.area,
      ``BKP.Tube.System.comparison_exists,
      ``BKP.Coarea.Polar.Upper.total,
      ``BKP.Seam.MaxSystem.short_in_complement]),
    ("lem:projection", [
      ``BKP.PaperAssembly.projection,
      ``BKP.Tube.System.Comparison.projection_rectifiable,
      ``BKP.Coarea.Polar.Upper.weighted]),
    ("lem:dual", [
      ``BKP.Tree.Paired.Boundary.Projected.eq_row,
      ``BKP.Coarea.Motion.Geometry.seam_sum,
      ``BKP.Tree.Paired.Boundary.Filled.boundary_zero,
      ``BKP.Tree.Paired.graph_rank,
      ``BKP.Tree.Paired.graph_rank_int]),
    ("lem:pairing", [
      ``BKP.Tube.System.Comparison.paper_simple,
      ``BKP.Tube.System.Comparison.paper_circuit,
      ``BKP.Tube.System.Comparison.paper_signed_circuit,
      ``BKP.Tree.Paired.ordered_tree_circuit,
      ``BKP.Tree.Paired.Caps.Rims.connections]),
    ("lem:blocks", [
      ``BKP.Tree.Paired.Boundary.Projected.blocks_basis,
      ``BKP.Tree.Paired.Boundary.Projected.mark_basis,
      ``BKP.Tree.Paired.Boundary.normalized_without_pairs,
      ``BKP.Seam.Lifted.facts]),
    ("lem:embed", [
      ``BKP.CoreIntegral.Drawing.embedded_subgraph,
      ``BKP.CoreIntegral.Drawing.prune,
      ``BKP.CoreIntegral.Drawing.signed_coordinate,
      ``BKP.EdgeDual.components,
      ``BKP.Intersection.integral_short_core]),
    ("lem:separate", [
      ``BKP.Tube.System.Comparison.paper_candidates,
      ``BKP.Coarea.Motion.Geometry.chosen_bases,
      ``BKP.Coarea.Motion.Geometry.select_laminar,
      ``BKP.Coarea.Nest.parity]),
    ("lem:laminar", [
      ``BKP.Lattice.laminar_totallyUnimodular,
      ``BKP.PaperAssembly.Six.realization,
      ``BKP.Lattice.crossing_basis_obstruction,
      ``BKP.Coarea.Oriented.IntegralRows.seam_basis]),
    ("lem:once", [
      ``BKP.Pair.product_basis_once,
      ``BKP.Pair.sum_basis_once,
      ``BKP.Pair.surface_chart_comparison]),
    ("sec:assembly", [
      ``BKP.PaperTree.conversion,
      ``BKP.PaperTree.after_lifting,
      ``BKP.PaperAssembly.normalized_63,
      ``BKP.assembly_normalized,
      ``BKP.MetricScale.surfaceArea_scale,
      ``BKP.restore_area,
      ``BKP.log_conversion]),
    ("sec:integral", [
      ``BKP.Tree.Paired.SignedPassage.paper_det,
      ``BKP.Coarea.Oriented.CorePair.paper_abs,
      ``BKP.CoreIntegral.change_coefficients,
      ``BKP.Intersection.SignedVolume.nondegenerate]),
    ("sec:pair", [
      ``BKP.Paper.sign_of_single_meeting,
      ``BKP.SingleSign.unit_of_ne,
      ``BKP.Pair.pair_of_short_basis]),
    ("app:cut", [
      ``BKP.Seam.Admissible.codim_exact,
      ``BKP.Seam.Admissible.complement,
      ``BKP.Seam.Common.rank,
      ``BKP.PaperSurface.cap_relative,
      ``BKP.PaperSurface.cap_boundary_image]),
    ("app:genus", [
      ``BKP.Genus.independent_iff_connected,
      ``BKP.Genus.image_eq,
      ``BKP.Genus.betti_iff,
      ``BKP.Genus.greatest,
      ``BKP.Genus.integral_iff]),
    ("app:surface", [
      ``BKP.Intersection.FlatLoop.exchange_polygons,
      ``BKP.Intersection.surfaceForm_test,
      ``BKP.Intersection.surfaceForm_symmetric,
      ``BKP.Intersection.surfaceForm_nondegenerate,
      ``BKP.Coarea.Contour.total_zero,
      ``BKP.Coarea.Oriented.Good.total_zero]),
    ("app:sign", [
      ``BKP.Intersection.SignedVolume.skew,
      ``BKP.Intersection.SignedVolume.form_reduce,
      ``BKP.Intersection.Geometric.form_pairs,
      ``BKP.Intersection.Geometric.form_points,
      ``BKP.Intersection.Geometric.unique_chart,
      ``BKP.Intersection.Geometric.unique_extension,
      ``BKP.Original.counts_iff,
      ``BKP.Original.positive_meeting]),
    ("app:free", [
      ``BKP.Paper.no_torsion,
      ``BKP.Intersection.surface_torsion_free,
      ``BKP.Intersection.surface_free,
      ``BKP.Intersection.surface_integral_rank]),
    ("app:geodesic", [
      ``BKP.Diagonal.diagonal_smooth,
      ``BKP.GeodesicODE.geodesic_equation,
      ``BKP.GeodesicODE.zero_acceleration,
      ``BKP.Original.equation,
      ``BKP.Original.variation_piece,
      ``BKP.Original.variation_run,
      ``BKP.Original.variation_eq_speed,
      ``BKP.Original.pathELength_run,
      ``BKP.Original.pathELength_period,
      ``BKP.Original.integral_speed,
      ``BKP.Original.periodic_run]),
    ("app:projective", [
      ``BKP.ExampleProjective.rank_one,
      ``BKP.ExampleProjective.not_log_product]),
    ("conventions", [
      ``BKP.Simplex.mathlibEquiv_loop,
      ``BKP.Simplex.mathlibNatIso_loop,
      ``BKP.Statement.area_formula,
      ``BKP.CanonicalSurface.metric_is,
      ``BKP.Density.surfaceArea_eq_gram])]
  let env ← getEnv
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  for h : i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]
    unless (`BKP).isPrefixOf n do continue
    for ci in env.header.moduleData[i]!.constants do
      owner := owner.insert ci.name n
      data := data.insert ci.name ci
  let finals := #[
    ``BKP.Original.product_by_speed, ``BKP.Original.pair_by_speed,
    ``BKP.surface_full, ``BKP.surface_mod_two, ``BKP.surface_integer,
    ``BKP.surface_pair, ``BKP.bkp_product, ``BKP.bkp_pair, ``BKP.bkp_unit_pair,
    ``BKP.Statement.product, ``BKP.Statement.pair, ``BKP.Original.geometric_product,
    ``BKP.Original.geometric_3_9, ``BKP.Original.log_bound, ``BKP.Original.exact_range]
  let mut labels : Std.HashSet String := {}
  let mut listed : Std.HashSet Name := {}
  let mut todo : Array Name := #[]
  let mut total : Nat := 0
  for (label, items) in groups do
    if labels.contains label || items.isEmpty then throwError "bad group {label}"
    labels := labels.insert label
    for a in items do
      let some ci := data[a]? | throwError "missing project declaration {a}"
      let some val := ci.value? true | throwError "no proof for {a}"
      unless ci.isTheorem && !ci.isUnsafe && !ci.isPartial && !ci.type.hasSorry &&
          !val.hasSorry do throwError "not a verified theorem: {a}"
      for ax in ← collectAxioms a do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{a} depends on {ax}"
      if label != "thm:main" && label != "cor:pair" then todo := todo.push a
      listed := listed.insert a
      total := total + 1
      let some r ← findDeclarationRanges? a | throwError "missing source range: {a}"
      let line := r.selectionRange.pos.line
      unless line > 0 && line ≤ r.range.endPos.line do throwError "bad source range: {a}"
      logInfo m!"[{label}] {owner[a]!}:{line} / {a}\n{ci.type}"
  unless labels.size == 34 do throwError "incomplete list"
  let mut seen : Std.HashSet Name := {}
  while let some a := todo.back? do
    todo := todo.pop
    if seen.contains a then continue
    if finals.contains a then throwError "an intermediate result uses final theorem {a}"
    seen := seen.insert a
    for b in data[a]!.getUsedConstantsAsSet do
      if data.contains b && !seen.contains b then todo := todo.push b
  logInfo m!"{labels.size} groups, {total} entries, {listed.size} distinct theorems, {seen.size} declarations checked for dependence on final claims"
