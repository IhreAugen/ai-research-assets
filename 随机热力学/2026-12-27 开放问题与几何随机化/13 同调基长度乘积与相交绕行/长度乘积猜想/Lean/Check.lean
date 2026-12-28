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

#print axioms BKP.finite_area
#print axioms BKP.local_null_ball
#print axioms BKP.local_null_length
#print axioms BKP.surface_minimizer
#print axioms BKP.geodesic_minimizer
#print axioms BKP.hasShortBasis_of_block_loops
#print axioms BKP.loop_of_class_int
#print axioms BKP.loop_of_class_modTwo
#print axioms BKP.finite_H1
#print axioms BKP.shortest_nonzero_modTwo
#print axioms BKP.surface_H1_finite
#print axioms BKP.surface_shortest_sum
#print axioms BKP.surface_shortest_product
#print axioms BKP.short_basis_iff_loops
#print axioms BKP.Tree.Paired.ordered_circuit
#print axioms BKP.Tree.Paired.paid_cycles

#print axioms BKP.Pair.sum_basis_halves
#print axioms BKP.Pair.product_basis_halves
#print axioms BKP.Pair.pair_of_short_basis

#print axioms BKP.surfaceArea_pos
#print axioms BKP.MetricScale.surfaceArea_scale
#print axioms BKP.MetricScale.riemannianEDist_up
#print axioms BKP.MetricScale.short_basis_iff
#print axioms BKP.surfaceClaim_iff_normalized
#print axioms BKP.twice_dist_loop
#print axioms BKP.Ball.SectionData.both
#print axioms BKP.Ball.SectionData.lower
#print axioms BKP.Ball.area_lower
#print axioms BKP.Ball.core_from_slices
#print axioms BKP.Tree.Paired.read_from_caps
#print axioms BKP.Tree.Paired.pairing_from_caps
#print axioms BKP.Tree.Paired.Boundary.Filled.boundary_zero
#print axioms BKP.Tree.Paired.Boundary.Sources.component_bound
#print axioms BKP.Tree.Paired.Boundary.normalized_from_local

#print axioms BKP.Pair.surface_chart_comparison
#print axioms BKP.Pair.surface_pair_of_claim

#print axioms BKP.thick_from_slices
#print axioms BKP.thick_from_balls
#print axioms BKP.ControlledChart.systole
#print axioms BKP.ControlledChart.area
#print axioms BKP.normalized_chart_sum
#print axioms BKP.short_basis_of_charts
#print axioms BKP.CoreIntegral.Drawing.connected_reduction
#print axioms BKP.CoreIntegral.change_coefficients
#print axioms BKP.CoreIntegral.Drawing.core_from_perturbation
#print axioms BKP.CoreIntegral.Drawing.integral_core_free
#print axioms BKP.Coarea.Atlas.coarea
#print axioms BKP.Coarea.Atlas.bounded
#print axioms BKP.Coarea.tree_from_local
#print axioms BKP.Coarea.Atlas.band_bound
#print axioms BKP.Coarea.ball_from_local

#print axioms BKP.common_basis_iff
#print axioms BKP.full_iff_two_claims
#print axioms BKP.full_implies_bkp
#print axioms BKP.Coarea.Atlas.of_coordinates
#print axioms BKP.Coarea.planar_isodiametric
#print axioms BKP.Coarea.area_eq_pi_div_four
#print axioms BKP.Coarea.total_area
#print axioms BKP.Coarea.surface_levels
#print axioms BKP.Ball.odd_roots_iff
#print axioms BKP.Ball.odd_level
#print axioms BKP.Ball.ae_regularOn
#print axioms BKP.Ball.odd_half
#print axioms BKP.Ball.LevelCurves.section_exists
#print axioms BKP.Intersection.Sides.evenHits_of_halves
#print axioms BKP.Ball.ae_sections
#print axioms BKP.Ball.Approximation.of_coordinates
#print axioms BKP.Ball.sliceable_of_levels
#print axioms BKP.Ball.core_from_levels

#print axioms BKP.Segments.embedded_core_from_balls
#print axioms BKP.Segments.ShortCore.integral
#print axioms BKP.Segments.surface_simple_polygons
#print axioms BKP.Segments.Radial.surface_star
#print axioms BKP.Intersection.LocallyFlat.dual
#print axioms BKP.Intersection.LoopSystem.nonsingular
#print axioms BKP.Intersection.LoopSystem.pairing
#print axioms BKP.Sard.plane
#print axioms BKP.Sard.scalar
#print axioms BKP.Sard.pair
#print axioms BKP.Sard.triple
#print axioms BKP.Sard.finite_pair
#print axioms BKP.Sard.tree_exclusions
#print axioms BKP.Coarea.Atlas.smooth
#print axioms BKP.Coarea.smooth_weighted
#print axioms BKP.Coarea.smooth_critical
#print axioms BKP.Ball.slices_of_smooth
#print axioms BKP.Coarea.smooth_in_position
#print axioms BKP.Coarea.local_of_smooth

#print axioms BKP.Coarea.Smoothing.smooth_above
#print axioms BKP.Coarea.Smoothing.ball_distance
#print axioms BKP.Coarea.Smoothing.tree_distances
#print axioms BKP.Coarea.Motion.Walls.motion
#print axioms BKP.Coarea.Motion.region_arcs
#print axioms BKP.Coarea.Motion.region_perimeter
#print axioms BKP.Intersection.GraphResolution.of_regions
#print axioms BKP.Intersection.GraphResolution.geodesic_polygonal
#print axioms BKP.Intersection.flatPolygons_of_diagonal
#print axioms BKP.Intersection.geodesic_flat
#print axioms BKP.Intersection.pairing_of_diagonal
#print axioms BKP.Rounding.SmoothSimple.embedding
#print axioms BKP.Rounding.SmoothSimple.contMDiff
#print axioms BKP.Rounding.SmoothSimple.velocity_ne_zero
#print axioms BKP.Rounding.surface_simple_loops
#print axioms BKP.Pair.DiagonalC2.run_mdiff
#print axioms BKP.Ball.trace_differentiable
#print axioms BKP.Line.Charts.two_arcs
#print axioms BKP.Line.Charts.circles
#print axioms BKP.Coarea.finite_arcs
#print axioms BKP.Ball.regular_levels
#print axioms BKP.Ball.core_of_diagonal
#print axioms BKP.Ball.area_of_diagonal
#print axioms BKP.Ball.embedded_of_diagonal
#print axioms BKP.short_basis_thick
#print axioms BKP.Coarea.tree_of_weight
#print axioms BKP.Velocity.super_smooth
#print axioms BKP.Endpoint.Tensor.solve

#print axioms BKP.Diagonal.diagonal_smooth
#print axioms BKP.Diagonal.diagonal_C2
#print axioms BKP.Intersection.FlatLoop.exchange_polygons
#print axioms BKP.Intersection.surface_nonsingular
#print axioms BKP.Coarea.Motion.weighted_tree
#print axioms BKP.Coarea.Motion.Piecewise.circles
#print axioms BKP.Singular.induced_loop
#print axioms BKP.Singular.induced_homotopy
#print axioms BKP.Seam.surface_largest
#print axioms BKP.Seam.MaxSystem.short_in_complement
#print axioms BKP.surface_core
#print axioms BKP.surface_short_graph
#print axioms BKP.thick_surface
#print axioms BKP.Seam.short_simple
#print axioms BKP.thick_of_simple
#print axioms BKP.thick_of_empty_maximal
#print axioms BKP.Seam.Common.kill
#print axioms BKP.Seam.Common.unit
#print axioms BKP.Seam.Lifts.onto
#print axioms BKP.Seam.Lifts.family
#print axioms BKP.Seam.Common.core
#print axioms BKP.Seam.Lifted.nonsingular

#print axioms BKP.Germ.path_local
#print axioms BKP.Germ.zero_on_cycles
#print axioms BKP.Germ.Atlas.jump_constant
#print axioms BKP.Germ.Atlas.rank_bound
#print axioms BKP.Germ.codim_bound
#print axioms BKP.Germ.connected_of_full
#print axioms BKP.Tube.band_exists
#print axioms BKP.Tube.system_exists
#print axioms BKP.Tube.System.collar_unique
#print axioms BKP.Tube.System.collar_onto
#print axioms BKP.Tube.Band.parity
#print axioms BKP.Intersection.surfaceForm_nondegenerate
#print axioms BKP.Intersection.surfaceForm_symmetric
#print axioms BKP.Intersection.surfaceForm_seam
#print axioms BKP.Intersection.surfaceForm_alternating
#print axioms BKP.Intersection.exists_contours
#print axioms BKP.Seam.Admissible.codim
#print axioms BKP.Seam.avoids_surface
#print axioms BKP.Seam.Admissible.orthogonal_surface
#print axioms BKP.Seam.Admissible.codim_exact
#print axioms BKP.Seam.Admissible.complement
#print axioms BKP.Seam.self_intersection
#print axioms BKP.Seam.even_iff
#print axioms BKP.Seam.odd_iff
#print axioms BKP.Seam.oriented_count
#print axioms BKP.Seam.Common.rank
#print axioms BKP.Seam.Common.lifted
#print axioms BKP.Seam.Lifted.facts
#print axioms BKP.Coarea.Contour.total_zero
#print axioms BKP.Coarea.Contour.total_local
#print axioms BKP.Coarea.Motion.Geometry.sources_of_probes
#print axioms BKP.Coarea.Motion.Geometry.all_rows

#print axioms BKP.Tube.length_formula
#print axioms BKP.Tube.System.rim_square
#print axioms BKP.Tube.System.ann_match
#print axioms BKP.Tube.System.put_open
#print axioms BKP.Tube.System.hat_frontier
#print axioms BKP.Tube.System.project_cont
#print axioms BKP.Tube.System.capped_path
#print axioms BKP.Tube.System.attach_smooth
#print axioms BKP.Tube.System.disc_contract
#print axioms BKP.Tube.System.rim_arc
#print axioms BKP.Tube.System.project_rim_edist
#print axioms BKP.Coarea.Polar.Upper.total
#print axioms BKP.Coarea.Polar.Upper.weighted
#print axioms BKP.Coarea.Polar.Lower.short_arc_closure
#print axioms BKP.Contact.approximate
#print axioms BKP.Contact.approximate_loop
#print axioms BKP.Intersection.surfaceForm_open
#print axioms BKP.Seam.common_of_open
#print axioms BKP.Tree.Paired.Caps.Rims.route
#print axioms BKP.Tree.Paired.Caps.Rims.replace
#print axioms BKP.Tree.Paired.Caps.Rims.bottom_loop
#print axioms BKP.Tree.Paired.Caps.Rims.lifts

#print axioms BKP.Tube.System.comparison_exists
#print axioms BKP.Tube.System.Comparison.hemisphere
#print axioms BKP.Tube.System.Comparison.bottom_length
#print axioms BKP.Tube.System.Comparison.paired_tree
#print axioms BKP.Tube.System.Comparison.area_core
#print axioms BKP.Tube.System.normalArc_read
#print axioms BKP.Tube.variation_uniform
#print axioms BKP.Tube.System.inward_same
#print axioms BKP.Tube.System.inward_bound
#print axioms BKP.Tree.Paired.Caps.Rims.connections
#print axioms BKP.Tree.Paired.read_from_corridors
#print axioms BKP.Tree.Paired.Boundary.normalized_without_pairs
#print axioms BKP.Tree.Paired.Boundary.normalized_from_reads
#print axioms BKP.Tube.System.Comparison.lift_all
#print axioms BKP.Tube.System.Comparison.reduced_rank
#print axioms BKP.Tube.System.Comparison.lifted_basis
#print axioms BKP.Tube.System.Comparison.reads_modTwo
#print axioms BKP.Tube.System.Comparison.assemble_surface
#print axioms BKP.normalized_mod_two
#print axioms BKP.surface_mod_two
#print axioms BKP.bkp_mod_two
#print axioms BKP.product_mod_two
#print axioms BKP.bkp_product

#print axioms BKP.surface_pair
#print axioms BKP.bkp_pair

#print axioms BKP.Intersection.surface_torsion_twice
#print axioms BKP.Intersection.surface_torsion_free
#print axioms BKP.Intersection.surface_free
#print axioms BKP.Intersection.surface_integral_rank
#print axioms BKP.Intersection.surface_integral_basis
#print axioms BKP.Intersection.Potential.Signed.smooth_loop_at
#print axioms BKP.Intersection.SignedVolume.skew
#print axioms BKP.Intersection.SignedVolume.form_reduce
#print axioms BKP.Intersection.SignedVolume.nondegenerate
#print axioms BKP.Tube.System.Comparison.signed_common
#print axioms BKP.Tube.System.Comparison.reads_integer
#print axioms BKP.Tree.Paired.SignedPassage.projected_unit
#print axioms BKP.CoreIntegral.Drawing.prune
#print axioms BKP.CoreIntegral.Drawing.signed_coordinate
#print axioms BKP.Intersection.integral_short_core
#print axioms BKP.EdgeDual.gauge_exists
#print axioms BKP.EdgeDual.Gauge.prescribe
#print axioms BKP.EdgeDual.transverse_off
#print axioms BKP.EdgeDual.marked_zero
#print axioms BKP.EdgeDual.one_edge
#print axioms BKP.EdgeDual.small_graph
#print axioms BKP.EdgeDual.lifted
#print axioms BKP.EdgeDual.on_caps
#print axioms BKP.Coarea.Motion.Geometry.select_laminar
#print axioms BKP.Coarea.Oriented.Good.total_zero
#print axioms BKP.Tube.System.Comparison.integral_rows
#print axioms BKP.Tube.System.Comparison.normalized_given_lift
#print axioms BKP.Tube.System.Comparison.integral_given_components
#print axioms BKP.EdgeDual.components
#print axioms BKP.restore_integral
#print axioms BKP.normalized_integer
#print axioms BKP.surface_integer
#print axioms BKP.surface_full
#print axioms BKP.rank_one_obstruction
#print axioms BKP.product_integral
#print axioms BKP.oriented_rank_even
#print axioms BKP.twice_genus
#print axioms BKP.bkp_signed_pair

#print axioms BKP.CanonicalSurface.finite_distance
#print axioms BKP.CanonicalSurface.topology_eq
#print axioms BKP.CanonicalSurface.metric_is
#print axioms BKP.CanonicalSurface.area_check
#print axioms BKP.CanonicalSurface.length_product
#print axioms BKP.CanonicalSurface.path_product
#print axioms BKP.CanonicalSurface.log_product
#print axioms BKP.Density.surfaceArea_eq_gram
#print axioms BKP.Density.surfaceArea_eq_gram_of_target
#print axioms BKP.Density.exists_smooth_formula
#print axioms BKP.bkp_product_gram
#print axioms BKP.product_integral_gram
#print axioms BKP.Simplex.standard
#print axioms BKP.Simplex.standard_loop
#print axioms BKP.Simplex.standard_natural
#print axioms BKP.Simplex.mathlibEquiv_loop
#print axioms BKP.Simplex.mathlibNatIso
#print axioms BKP.Simplex.mathlibNatIso_loop
#print axioms BKP.Simplex.MathlibHomology.betti_eq
#print axioms BKP.Simplex.MathlibHomology.product_mod_two
#print axioms BKP.Simplex.MathlibHomology.bkp_product
#print axioms BKP.Simplex.MathlibHomology.product_integral
#print axioms BKP.Simplex.MathlibHomology.bkp_signed_pair
#print axioms BKP.SingleSign.unit_of_ne
#print axioms BKP.bkp_unit_pair
#print axioms BKP.CanonicalSurface.unit_pair
#print axioms BKP.Statement.area_formula
#print axioms BKP.Statement.product
#print axioms BKP.Statement.pair
#print axioms BKP.ExampleTorus.oriented
#print axioms BKP.ExampleTorus.rank_eq_two
#print axioms BKP.ExampleTorus.rank_integer
#print axioms BKP.ExampleTorus.area_one

#print axioms BKP.ExampleProjective.rank_one
#print axioms BKP.ExampleProjective.counterexample
#print axioms BKP.ExampleProjective.not_all_positive_ranks
#print axioms BKP.ExampleProjective.not_log_product
#print axioms BKP.ExampleTorus.actual_surface
#print axioms BKP.ExampleTorus.via_full
#print axioms BKP.ExampleTorus.via_integral
#print axioms BKP.ExampleTorus.via_pair
#print axioms BKP.ExampleTorus.optimal_basis
#print axioms BKP.ExampleTorus.integer_determinant
#print axioms BKP.ScalarBracket.mvfderiv_mlieBracket
#print axioms BKP.VelocityField.extend
#print axioms BKP.GeodesicODE.bound
#print axioms BKP.GeodesicODE.calibrated
#print axioms BKP.GeodesicODE.zero_acceleration
#print axioms BKP.GeodesicODE.geodesic_equation
#print axioms BKP.Original.equation
#print axioms BKP.Original.log_bound
#print axioms BKP.Original.all_ranks
#print axioms BKP.Original.exact_range
#print axioms BKP.Original.printed_false
#print axioms BKP.Original.pair_bound
#print axioms BKP.Original.conjecture_3_9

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
