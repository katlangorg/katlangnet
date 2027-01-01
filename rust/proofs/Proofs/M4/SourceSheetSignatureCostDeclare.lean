import Proofs.M4.SourceSheetSignatureCostOrder
import Proofs.M4.SourceFinalPlansBegun

/-! Nominal registration. The only possible equation is that of the root.
The written clause gets an external target even for a nullary declaration. -/

namespace RustM4.Sheet.SourceSheetSignatureCost

open Aeneas.Std katlang_kernel RustM2 SourceSheetPrograms SourceSheetResolution

open Configured.Idle (one Seed)
open Configured.SourceSealing (push_ran)
open Access.Root (Returns returns_admissible frame_at)
open scoped Access.Root

variable {o : Opening} {s : scope.Scopes} {f : «structure».Facts}
  {c d : signature.Selection} {g h : graph.Graph} {i : graph.Instance}
  {y z : signature.System} {k : Option signature.Key}

def Unused (v : alloc.vec.Vec signature.Use) :=
  ∀ u ∈ v.val, u.callee = none

private theorem reopened (g : graph.Graph) : ∀ v, Unused v →
    Returns (fun p => Unused p.1) (signature.System.reopen_loop0 v g) := by
  apply signature.System.reopen_loop0.fixpoint_induct g
    (motive := fun loop => ∀ v, Unused v → Returns (fun p => Unused p.1) (loop v))
  · frame_admissible
  intro loop ih v old p run
  dsimp only at run
  split at run
  · obtain ⟨u,new,run⟩ := returned run
    obtain ⟨w,add,run⟩ := returned run
    apply ih w _ p run
    intro x hit
    rw [push_ran add] at hit
    rcases List.mem_append.mp hit with mem|mem
    · exact old _ mem
    cases List.mem_singleton.mp mem
    cases Result.ok_injective new
    exact rfl
  cases Result.ok_injective run
  exact old

theorem opening (empty : signature.Selection.empty = .ok c)
    (run : signature.Selection.reopen c g = .ok d) : Seed d ∧ Unused d.system.uses := by
  refine ⟨Configured.Idle.seed empty run,?_⟩
  simp only [signature.Selection.empty,signature.System.new,scope.Index.new,catalog.Table.new,
    catalog.Catalog.new,bind_ok] at empty
  cases Result.ok_injective empty
  rw [signature.Selection.reopen,signature.System.reopen] at run
  obtain ⟨_,work,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  obtain ⟨⟨_,_⟩,start,work⟩ := returned work
  obtain ⟨⟨_,_⟩,_,work⟩ := returned work
  cases Result.ok_injective work
  exact reopened g _ (by simp [Unused]) _ start

structure Heads (o : Opening) (g : graph.Graph) (own : graph.Patterns) : Prop where
  root : ∃ a, graph.Graph.body g 0#usize = .ok a ∧ a.kind = .Inferred ∧
    a.assignment = none ∧ a.parameters = own
  child : ∀ d, o.c = some d → ∃ a, graph.Graph.body g d.prop.body = .ok a ∧ a.kind = .Written

def nominal (own : graph.Patterns) (link : Bool) : signature.Equation :=
  ⟨0#usize,own,link,alloc.vec.Vec.new _⟩

/-- Registration may miss the slot in the mutable slice. In that case the
immediately following key lookup cannot return. With a slot, read back
the exact entry that registration wrote. -/
private theorem registered {a} (get : graph.Graph.body g i = .ok a)
    (kind : a.kind = .Written ∨ (a.kind = .Inferred ∧ a.assignment = none))
    (step : signature.equations.System.register y g f i = .ok (z,h))
    (key : signature.System.key z i = .ok k) :
    h = g ∧ z.units = y.units ∧ z.earlier = y.earlier ∧ z.uses = y.uses ∧
    (a.kind = .Written → k = none ∧ z.equations = y.equations) ∧
    (a.kind = .Inferred → k = some (alloc.vec.Vec.len y.equations) ∧
      ∃ link, z.equations.val = y.equations.val ++ [⟨i,a.parameters,link,alloc.vec.Vec.new _⟩]) := by
  rw [signature.equations.System.register,get,bind_ok] at step
  obtain ⟨⟨u,t,x⟩,made,step⟩ := returned step
  obtain ⟨⟨_,_⟩,deref,step⟩ := returned step
  obtain ⟨⟨_,_⟩,slot,step⟩ := returned step
  have size := Configured.SourceFinalPlans.slot_ran deref slot
  cases Result.ok_injective deref
  cases Result.ok_injective ((RustM3.update u.signatures i).symm.trans slot)
  cases entry : u.signatures.val[i.val]? with
  | none =>
    rw [entry] at step
    cases Result.ok_injective step
    have missed : (alloc.vec.Vec.mk (u.signatures.slice.set_opt i none)).val[i.val]? = none := by
      rw [List.getElem?_eq_none_iff,size]
      exact List.getElem?_eq_none_iff.mp entry
    simp only [signature.System.key,signature.System.signature,fetch,deref_val,missed,bind_ok] at key
    simp at key
  | some old =>
    rw [entry] at step
    cases Result.ok_injective step
    change signature.System.key {u with signatures := RustM3.write u.signatures i x} i = .ok k at key
    have found : (RustM3.write u.signatures i x).val[i.val]? = some x := by
      rw [RustM3.write_val,List.getElem?_set_self (List.getElem?_eq_some_iff.mp entry).1]
    simp only [signature.System.key,signature.System.signature,fetch,deref_val,found,bind_ok] at key
    rcases kind with hw|⟨hi,no⟩
    · rw [hw] at made
      cases Result.ok_injective made
      cases Result.ok_injective key
      exact ⟨rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl⟩,by simp [hw]⟩
    rw [hi] at made
    simp only [no,bind_ok,Bool.false_eq_true,↓reduceIte] at made
    obtain ⟨⟨_,_⟩,make,made⟩ := returned made
    obtain ⟨link,_,make⟩ := returned make
    obtain ⟨v,push,make⟩ := returned make
    cases Result.ok_injective make
    cases Result.ok_injective made
    cases Result.ok_injective key
    exact ⟨rfl,rfl,rfl,rfl,by simp [hi],fun _ => ⟨rfl,link,push_ran push⟩⟩

/-- A missing region leaves the first unit empty, even though its
equation is still present in the equation vector. -/
def Keys (v : alloc.vec.Vec (alloc.vec.Vec signature.Key)) :=
  v = Configured.Idle.singleton (alloc.vec.Vec.new _) ∨
    v = Configured.Idle.singleton (Configured.Idle.singleton 0#usize)

structure Registered (own : graph.Patterns) (z : signature.System) : Prop where
  units : Keys z.units
  equations : ∃ link, z.equations = Configured.Idle.singleton (nominal own link)
  earlier : z.earlier = 0#usize
  uses : Unused z.uses

private abbrev loop (s : scope.Scopes) (f : «structure».Facts) it y g :=
  signature.equations.System.declare_loop1 it y g s.levels s.order s.earlier s.start s.regions
    s.unused s.sites s.properties s.captures s.inferred s.excluded s.indexed s.module_reads f

variable {own : graph.Patterns}

private theorem finish {it} (heads : Heads o g own) (prior : Registered own y)
    (tail : Rest it (o.c.map fun a => a.prop.body).toList)
    (run : loop s f it y g = .ok (z,h)) : Registered own z ∧ h = g := by
  unfold loop at run
  rw [signature.equations.System.declare_loop1] at run
  cases hc : o.c with
  | none =>
    rw [hc] at tail
    rw [exhausted tail,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨prior,rfl⟩
  | some d =>
    rw [hc] at tail
    obtain ⟨next,step,stop⟩ := RustM2.more (show Rest it [d.prop.body] from tail)
    rw [step,bind_ok] at run
    obtain ⟨⟨w,j⟩,reg,run⟩ := returned run
    obtain ⟨k,ask,run⟩ := returned run
    obtain ⟨a,get,kind⟩ := heads.child d hc
    obtain ⟨rfl,units,time,uses,written,_⟩ := registered get (.inl kind) reg ask
    obtain ⟨rfl,eq⟩ := written kind
    simp only at run
    rw [signature.equations.System.declare_loop1,exhausted stop,bind_ok] at run
    cases Result.ok_injective run
    exact ⟨⟨units.symm ▸ prior.units,eq.symm ▸ prior.equations,time.trans prior.earlier,
      uses.symm ▸ prior.uses⟩,rfl⟩

private theorem declareLoop {it} (heads : Heads o g own) (empty : Seed c)
    (uses : Unused c.system.uses)
    (rest : Rest it (0#usize :: (o.c.map fun a => a.prop.body).toList))
    (run : loop s f it (Configured.Idle.firstUnit c.system) g = .ok (z,h)) :
    Registered own z ∧ h = g := by
  obtain ⟨next,step,tail⟩ := RustM2.more rest
  rw [loop,signature.equations.System.declare_loop1,step,bind_ok] at run
  obtain ⟨⟨w,j⟩,reg,run⟩ := returned run
  obtain ⟨k,ask,run⟩ := returned run
  obtain ⟨a,get,kind,no,param⟩ := heads.root
  obtain ⟨rfl,units,time,same,_,root⟩ := registered get (.inr ⟨kind,no⟩) reg ask
  obtain ⟨rfl,link,eq⟩ := root kind
  have oneEq : w.equations = Configured.Idle.singleton (nominal own link) := by
    apply alloc.vec.Vec.ext
    simpa [Configured.Idle.firstUnit,empty.equations,param,Configured.Idle.singleton,nominal] using eq
  have first : w.earlier = 0#usize := time.trans empty.earlier
  have safe : Unused w.uses := same.symm ▸ uses
  have unit : w.units = Configured.Idle.singleton (alloc.vec.Vec.new _) := units
  have zero : alloc.vec.Vec.len (Configured.Idle.firstUnit c.system).equations = 0#usize := by
    rw [Configured.Idle.firstUnit,empty.equations]; rfl
  obtain ⟨⟨_,_⟩,access,run⟩ := returned run
  obtain ⟨l,_,run⟩ := returned run
  obtain ⟨⟨_,_⟩,hit,run⟩ := returned run
  cases Result.ok_injective access
  cases Result.ok_injective ((RustM3.update w.units l.region).symm.trans hit)
  cases check : w.units.val[l.region.val]? with
  | none =>
    rw [check] at run
    apply finish heads _ tail run
    exact ⟨.inl ((RustM3.Slots.untouched w.units l.region).trans unit),⟨link,oneEq⟩,first,safe⟩
  | some set =>
    rw [check] at run
    have low := (List.getElem?_eq_some_iff.mp check).1
    rw [unit] at low check
    have idx : l.region.val = 0 := by simp [Configured.Idle.singleton] at low; omega
    rw [idx] at check
    cases Option.some.inj check
    rw [zero] at run
    obtain ⟨v,push,run⟩ := returned run
    cases Result.ok_injective (push.symm.trans (one 0#usize))
    have full : RustM3.write w.units l.region (Configured.Idle.singleton 0#usize) =
        Configured.Idle.singleton (Configured.Idle.singleton 0#usize) := by
      apply alloc.vec.Vec.ext
      rw [RustM3.write_val,idx,unit]
      rfl
    apply finish heads _ tail run
    exact ⟨.inr full,⟨link,oneEq⟩,first,safe⟩

theorem declared (a : Settled o) (heads : Heads o g own) (empty : Seed c)
    (uses : Unused c.system.uses)
    (run : signature.equations.System.declare c.system g a.u a.f = .ok (z,h)) :
    Registered own z ∧ z.order.val = a.u.order.val ∧ h = g := by
  have stop : Rest ⟨alloc.vec.Vec.deref a.u.regions,0⟩ [] := by simp [Rest,a.order.2.1]
  simp only [signature.equations.System.declare,empty.units,one,core.slice.Slice.iter,
    bind_ok] at run
  rw [signature.equations.System.declare_loop0,exhausted stop,bind_ok,uncurry_apply_pair] at run
  simp only [bind_ok] at run
  obtain ⟨v,read,run⟩ := returned run
  obtain ⟨⟨w,j⟩,walk,run⟩ := returned run
  cases Result.ok_injective run
  have sorted := ordering a read
  have iter : Rest ⟨alloc.vec.Vec.deref v,0⟩ (0#usize :: (o.c.map fun d => d.prop.body).toList) :=
    by simp [Rest,sorted,a.order.1]
  obtain ⟨known,rfl⟩ := declareLoop heads empty uses iter walk
  exact ⟨⟨known.units,known.equations,known.earlier,known.uses⟩,sorted,rfl⟩

structure Prepared (own : graph.Patterns) (s : scope.Scopes) (c : signature.Selection) : Prop where
  system : Registered own c.system
  order : c.system.order.val = s.order.val
  plans : c.plans = alloc.vec.Vec.new _
  answers : c.answers = Configured.Idle.singleton none
  ranges : c.ranges = alloc.vec.Vec.new _

theorem prepared (empty : Seed c) (known : Registered own z) (order : z.order.val = s.order.val)
    (run : signature.Selection.prepare {c with system := z} = .ok d) :
    Prepared own s d := by
  obtain ⟨b,eq⟩ := known.equations
  have n : alloc.vec.Vec.len z.equations = 1#usize := by rw [eq]; rfl
  rw [signature.Selection.prepare,signature.Selection.prepare_loop0] at run
  simp [empty.answers,n,one] at run
  rw [signature.Selection.prepare_loop0] at run
  have first : alloc.vec.Vec.len (Configured.Idle.singleton (none : Option signature.Answer)) =
      1#usize := rfl
  simp only [first,n,lt_self_iff_false,↓reduceIte,bind_ok,uncurry_apply_pair] at run
  rw [signature.Selection.prepare_loop1] at run
  have no : ¬ alloc.vec.Vec.len c.plans < z.earlier := by simp [known.earlier]
  simp only [no,↓reduceIte,bind_ok] at run
  cases Result.ok_injective run
  exact ⟨known,order,empty.plans,rfl,empty.ranges⟩

end RustM4.Sheet.SourceSheetSignatureCost
