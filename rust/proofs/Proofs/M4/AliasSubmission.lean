import Generated.KatlangKernel
import Lean

/-! The two blocks share x, an alias reading z. In the first block z is
ordinary. In the second it is either that same ordinary declaration or
an alias reading x. All nodes, headers, names, access records and extents
are checked starting at the submitted operations. -/

namespace RustM4.Host.AliasPair

-- Use only the local equality provided by System.Platform.numBits_eq.
-- Reduction covers both target widths. The kernel checks the resulting
-- equality proofs, including this rewrite at each word-size occurrence.
open Lean in
scoped cbv_simproc ↓ width (System.Platform.numBits) := fun e => do
  for localDecl in ← getLCtx do
    if let some (_, lhs, rhs) := localDecl.type.eq? then
      if lhs == e then return .step rhs localDecl.toExpr true true
  return .rfl

open Aeneas.Std Aeneas.Std.Result katlang_kernel

private theorem room : 65536 ≤ Usize.max := by
  rcases Usize.bounds_eq with h|h <;> rw [h] <;> simp [U32.max,U64.max,U32.numBits,U64.numBits]

@[scoped cbv_eval] private theorem wordBound :
    Usize.max = 2^System.Platform.numBits - 1 := by
  simp [Usize.max,Usize.numBits,UScalarTy.numBits]

@[scoped cbv_eval] private theorem fixedBound : U32.max = 4294967295 := by
  simp [U32.max,U32.numBits]

@[scoped cbv_eval] private theorem scalarBound (t : UScalarTy) :
    UScalar.max t = 2^t.numBits - 1 := by
  simp only [UScalar.max]

attribute [scoped cbv_eval]
  admission.aliases.Chains.chase_loop0.eq_def
  admission.aliases.Chains.chase_loop1.eq_def
  admission.aliases.Chains.host_loop0.eq_def
  admission.aliases.Chains.host_loop1.eq_def
  admission.aliases.Chains.lexical_loop.eq_def
  admission.aliases.Chains.region_loop.eq_def
  admission.aliases.Chains.step_loop0.eq_def
  admission.aliases.Chains.step_loop1.eq_def
  admission.aliases.declares_loop.eq_def
  admission.declarations.Tracker.add_loop0.eq_def
  admission.declarations.Tracker.add_loop1.eq_def
  admission.invariants.Heads.family_loop.eq_def
  admission.invariants.arities_loop.eq_def
  admission.order.Order.heading_loop.eq_def
  admission.order.Order.record_loop.eq_def
  admission.order.alias_head_loop.eq_def
  admission.order.listed_loop.eq_def
  admission.order.parents_loop.eq_def
  admission.order.traverse_loop.eq_def
  admission.provenance.description_loop0.eq_def
  admission.provenance.description_loop1.eq_def
  admission.provenance.description_loop2.eq_def
  admission.provenance.description_loop3.eq_def
  admission.provenance.identify_loop.eq_def
  admission.provenance.incoming_loop.eq_def
  admission.provenance.verify_loop.eq_def
  admission.regions.Regions.below_loop.eq_def
  admission.regions.Regions.new_loop.eq_def
  admission.regions.Regions.union_loop.eq_def
  admission.regions.Union.join_loop.eq_def
  admission.regions.alias_names_loop.eq_def
  admission.validation.check_loop.eq_def
  admission.written.Shapes.expression_loop.eq_def
  admission.written.Shapes.family_loop.eq_def
  admission.written.Shapes.visit_loop0.eq_def
  admission.written.Shapes.visit_loop1.eq_def
  admission.written.declarations_loop.eq_def
  admission.written.metadata_loop0.eq_def
  admission.written.metadata_loop1.eq_def
  admission.written.metadata_loop2.eq_def
  budget.Size.of_loop0.eq_def
  budget.Size.of_loop1.eq_def
  budget.Size.of_loop2.eq_def
  catalog.Catalog.extend_loop.eq_def
  catalog.Catalog.find_loop.eq_def
  catalog.coefficients_loop.eq_def
  catalog.locate_loop.eq_def
  catalog.merge_loop.eq_def
  catalog.symbols_loop.eq_def
  graph.Names.intern_loop0.eq_def
  graph.Names.intern_loop1.eq_def
  host.Submission.algorithm_loop.eq_def
  host.bounds.declarations_loop0.eq_def
  host.bounds.declarations_loop0_loop0.eq_def
  host.bounds.declarations_loop1.eq_def
  host.bounds.declarations_loop2.eq_def
  host.bounds.declarations_loop2_loop0.eq_def
  host.bounds.declarations_loop2_loop1.eq_def
  host.bounds.patterns_loop0.eq_def
  host.bounds.patterns_loop0_loop0.eq_def
  host.bounds.valid_loop0.eq_def
  host.bounds.valid_loop1.eq_def
  host.bounds.valid_loop1_loop0.eq_def
  host.bounds.valid_loop2.eq_def
  host.bounds.valid_loop2_loop0.eq_def
  host.declare_loop.eq_def
  host.metadata_loop0.eq_def
  host.metadata_loop1.eq_def
  host.submit_loop.eq_def
  host.term_loop.eq_def
  preflight.Walk.refused_loop.eq_def
  preflight.check_loop.eq_def
  signature.shapes.Validity.check_levels_loop.eq_def
  signature.shapes.multiple_loop.eq_def

def singleton {α : Type} (x : α) : alloc.vec.Vec α :=
  .from [x] (by have := room; simp only [List.length_cons,List.length_nil]; omega)

def named (x : U16) := alloc.vec.Vec.deref (singleton x)

def two {α : Type} (x z : α) : alloc.vec.Vec α :=
  .from [x,z] (by have := room; simp only [List.length_cons,List.length_nil]; omega)

def pair (x z left right : Usize) : host.Level :=
  ⟨none,0#usize,two ⟨x,true,.Exported,left,none⟩ ⟨z,true,.Exported,right,none⟩⟩

def built (cycle : Bool) : Result (graph.Node × host.Submission) := do
  let s ← host.submission
  let (x,s) ← host.Submission.name s (named 120#u16)
  let (z,s) ← host.Submission.name s (named 122#u16)
  let (refZ,s) ← host.Submission.expression s (.Read z) (some ⟨33#usize,34#usize⟩)
  let (literal,s) ← host.Submission.expression s (.Boolean false) none
  let (refX,s) ← host.Submission.expression s (.Read x) (some ⟨44#usize,45#usize⟩)
  let (rows,s) ← host.Submission.rows s (singleton literal)
  let blank : host.Level := ⟨none,0#usize,.new _⟩
  let (link,s) ← host.Submission.algorithm s ⟨10#usize,blank,.Alias refZ true⟩
  let (value,s) ← host.Submission.algorithm s ⟨11#usize,blank,.User 0#usize true rows⟩
  let (back,s) ← host.Submission.algorithm s ⟨12#usize,blank,.Alias refX true⟩
  let scope : host.Body := .User 0#usize true 0#usize
  let (l,s) ← host.Submission.algorithm s ⟨21#usize,pair x z link value,scope⟩
  let (r,s) ← host.Submission.algorithm s ⟨22#usize,pair x z link (if cycle then back else value),scope⟩
  let (first,s) ← host.Submission.expression s (.Block l) none
  let (last,s) ← host.Submission.expression s (.Block r) none
  let (both,s) ← host.Submission.rows s (two first last)
  host.Submission.expression s (.List both) none

def frame (k : Usize) (b : graph.Definition) (r : graph.Rows) (ms : alloc.vec.Vec graph.Member) :
    graph.Algorithm :=
  ⟨k,k,none,false,none,b,false,0#usize,0#usize,ms,r,.new _,none⟩

def first : graph.Expression :=
  let loc := some (⟨0#usize,⟨33#usize,34#usize⟩⟩ : graph.Site)
  ⟨.Read 1#usize,loc,loc⟩

def last : graph.Expression :=
  let loc := some (⟨0#usize,⟨44#usize,45#usize⟩⟩ : graph.Site)
  ⟨.Read 0#usize,loc,loc⟩

def arena (cycle : Bool) (names : graph.Names) : graph.Graph :=
  { levels := .new _, next_identity := 5#usize, names
    nodes := .from [first,⟨.Boolean false,none,none⟩,last,
      ⟨.Block 3#usize,none,none⟩,⟨.Block 4#usize,none,none⟩,⟨.List 2#usize,none,none⟩]
      (by have := room; simp only [List.length_cons,List.length_nil]; omega)
    rows := .from [.new _, .from [1#usize] (by have := room; simp; omega),two 3#usize 4#usize]
      (by have := room; simp only [List.length_cons,List.length_nil]; omega)
    links := .new _
    patterns := .from [.new _] (by have := room; simp; omega)
    bodies := .from [
      frame 10#usize (.Alias 0#usize true false) 0#usize (.new _),
      frame 11#usize .Written 1#usize (.new _),
      frame 12#usize (.Alias 2#usize true false) 0#usize (.new _),
      frame 21#usize .Written 0#usize (two 0#usize 1#usize),
      frame 22#usize .Written 0#usize (two 2#usize 3#usize)]
      (by have := room; simp only [List.length_cons,List.length_nil]; omega)
    members := .from [
      ⟨3#usize,0#usize,none,0#usize,true,none⟩,⟨3#usize,1#usize,none,1#usize,true,none⟩,
      ⟨4#usize,0#usize,none,0#usize,true,none⟩,⟨4#usize,1#usize,none,if cycle then 2#usize else 1#usize,true,none⟩]
      (by have := room; simp only [List.length_cons,List.length_nil]; omega) }

def names : graph.Names :=
  let keys := two (⟨singleton 120#usize,.new _⟩ : catalog.Key) ⟨singleton 122#usize,.new _⟩
  let runs := two (alloc.vec.Vec.new Usize) (two 0#usize 1#usize)
  ⟨⟨keys,runs⟩,two (.Text (singleton 120#u16)) (.Text (singleton 122#u16))⟩

def publicAccess : alloc.vec.Vec host.Access :=
  .from [.Exported,.Exported,.Exported,.Exported] (by have := room; simp; omega)

def submitted (cycle : Bool) : host.Submission :=
  ⟨arena cycle names,publicAccess,.new _,false⟩

set_option maxHeartbeats 8000000 in
set_option cbv.maxSteps 400000 in
set_option maxRecDepth 8192 in
theorem constructed (cycle : Bool) : built cycle = .ok (5#usize,submitted cycle) := by
  rcases System.Platform.numBits_eq with h|h <;> cbv

/-- Project the decision of the actual admission entry. -/
def verdict (cycle : Bool) : Result admission.Verdict := do
  let d ← host.submit (submitted cycle) (.Expression 5#usize)
  .ok d.result

end RustM4.Host.AliasPair
