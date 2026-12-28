import BKP
import Lean.Util.CollectAxioms
open Lean Elab Command

/-!
# 对编译环境做独立审计

在工程根目录运行 lake env lean Audit.lean。文件不导入 Check 或 Verify。
枚举本目录的模块，遍历已导入的声明及其依赖。只检查名称列于代码中的
阶段是否真的出现在相关证明或其类型中，不能取代对命题含义的人工核对。
-/

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut source : Std.HashSet Name := {`BKP}
  for file in ← System.FilePath.readDir "BKP" do
    if file.path.extension == some "lean" then
      let some stem := file.path.fileStem | throwError "missing stem"
      source := source.insert (.str `BKP stem)
  let mut data : Std.HashMap Name ConstantInfo := {}
  let mut owner : Std.HashMap Name Name := {}
  let mut generated : Std.HashSet Name := {}
  let mut repeats : Nat := 0
  let mut nt : Nat := 0
  let mut nv : Nat := 0
  for h : i in [:env.header.moduleNames.size] do
    let n := env.header.moduleNames[i]
    unless (`BKP).isPrefixOf n do continue
    unless source.contains n do throwError "no corresponding source for {n}"
    nv := nv + 1
    for ci in env.header.moduleData[i]!.constants do
      let a := ci.name
      if ci.isAxiom then throwError "axiom: {a} in {n}"
      if ci.isUnsafe || ci.isPartial then
        -- 编译器产生的执行实现。下文还要排除任何证明对它们的引用。
        if ci.isTheorem then throwError "unsafe or partial theorem: {a}"
        unless #[`BKP.Tree.Paired.fare._unsafe_rec, `BKP.Tree.Paired.treeFare._unsafe_rec,
            `BKP.Tube.System.Capped.ctorIdx._impl].contains a do
          throwError "inspect new implementation stub {a} in {n}"
        generated := generated.insert a
        logInfo m!"implementation stub: {a}, unsafe {ci.isUnsafe}, partial {ci.isPartial}"
      if let some old := data[a]? then
        unless old.type == ci.type && old.value? true == ci.value? true &&
            old.isTheorem == ci.isTheorem && old.levelParams == ci.levelParams do
          throwError "conflicting declarations: {a} in {n}"
        repeats := repeats + 1
      let val := ci.value? true
      if ci.isTheorem then
        nt := nt + 1
        if val.isNone then throwError "theorem without value: {a}"
      if ci.type.hasSorry || (val.any (·.hasSorry)) then
        throwError "placeholder in {a}"
      for ax in ← collectAxioms a do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{a} depends on {ax}"
      data := data.insert a ci
      owner := owner.insert a n
  -- 自递归的实现另留给代码生成。两个逻辑定义本身必须是普通的、内核已检的定义。
  for root in [``BKP.Tree.Paired.fare, ``BKP.Tree.Paired.treeFare] do
    let some (.defnInfo d) := data[root]? | throwError "not a definition: {root}"
    unless d.safety == .safe do throwError "not a safe definition: {root}"
  for (name, ci) in data do
    if !generated.contains name then
      for x in ci.getUsedConstantsAsSet do
        if generated.contains x then throwError "{name} references {x}"
  for n in source do
    if (env.getModuleIdx? n).isNone then throwError "source not imported: {n}"
  unless nv == source.size && nt > 0 do throwError "module census failed"
  logInfo m!"{nv} BKP modules, {data.size} declarations, {nt} theorem records, {repeats} identical repeated records"
  let checks : List (Name × List Name) := [
    (``BKP.bkp_product, [``BKP.surface_mod_two, ``BKP.normalized_mod_two,
      ``BKP.Tube.System.Comparison.assemble_surface, ``BKP.Ball.core_of_diagonal]),
    (``BKP.surface_full, [``BKP.surface_mod_two, ``BKP.surface_integer,
      ``BKP.normalized_integer, ``BKP.EdgeDual.components, ``BKP.Ball.area_of_diagonal,
       ``BKP.Intersection.surface_free]),
    (``BKP.product_integral, [``BKP.surface_full, ``BKP.CoreIntegral.change_coefficients]),
    (``BKP.bkp_signed_pair, [``BKP.bkp_pair, ``BKP.Intersection.SignedVolume.form_reduce,
      ``BKP.twice_genus, ``BKP.surface_mod_two]),
    (``BKP.Statement.product, [``BKP.CanonicalSurface.length_product, ``BKP.surface_full,
      ``BKP.Simplex.mathlibEquiv_loop, ``BKP.Statement.area_formula,
      ``BKP.Density.Cells.area, ``BKP.Intersection.geodesic_periodic]),
    (``BKP.Statement.pair, [``BKP.bkp_unit_pair, ``BKP.SingleSign.unit_of_ne,
      ``BKP.Simplex.MathlibHomology.intersection_loops, ``BKP.Statement.area_formula]),
    (``BKP.Original.exact_range, [``BKP.ExampleProjective.rank_one,
      ``BKP.Original.log_bound, ``BKP.GeodesicODE.geodesic_equation,
      ``BKP.bkp_product, ``BKP.Simplex.mathlibEquiv_loop]),
    (``BKP.Original.conjecture_3_9, [``BKP.bkp_unit_pair,
      ``BKP.GeodesicODE.zero_acceleration, ``BKP.SingleSign.unit_of_ne]),
    (``BKP.Original.geometric_product, [``BKP.surface_full, ``BKP.Statement.area_formula,
      ``BKP.GeodesicODE.zero_acceleration, ``BKP.Simplex.mathlibEquiv_loop]),
    (``BKP.Original.geometric_3_9, [``BKP.bkp_unit_pair, ``BKP.Genus.betti_iff,
      ``BKP.Genus.Saturated.rank, ``BKP.Genus.image_eq,
      ``BKP.Original.velocity_unit, ``BKP.Original.positive_meeting,
      ``BKP.Intersection.Geometric.characterization, ``BKP.Intersection.Geometric.unique_sign,
      ``BKP.GeodesicODE.zero_acceleration]),
    (``BKP.Original.product_by_speed, [``BKP.Original.geometric_product,
      ``BKP.Original.pathELength_period, ``BKP.Original.periodic_run,
      ``BKP.Original.variation_eq_speed, ``BKP.Original.integral_speed,
      ``BKP.GeodesicODE.zero_acceleration]),
    (``BKP.Original.pair_by_speed, [``BKP.Original.geometric_pair,
      ``BKP.Original.positive_meeting, ``BKP.Original.pathELength_run,
      ``BKP.Original.periodic_run, ``BKP.Original.variation_eq_speed,
      ``BKP.Intersection.Geometric.characterization])]
  for (root, stages) in checks do
    let some info := data[root]? | throwError "missing {root}"
    unless info.isTheorem do throwError "expected theorem: {root}"
    let mut seen : Std.HashSet Name := {}
    let mut modules : Std.HashSet Name := {}
    let mut todo := #[root]
    let mut count : Nat := 0
    while let some x := todo.back? do
      todo := todo.pop
      if seen.contains x then continue
      let some ci := data[x]? | continue
      seen := seen.insert x
      modules := modules.insert owner[x]!
      if ci.isTheorem then count := count + 1
      for y in ci.getUsedConstantsAsSet do
        if data.contains y && !seen.contains y then todo := todo.push y
    for target in stages do
      unless seen.contains target do throwError "missing stage {target} for {root}"
    logInfo m!"{root}: {modules.size} modules, {seen.size} declarations, {count} theorems"
