import Proofs.M4.SourceScheduleRegions

/-! Any one new region can receive at most one owner per iteration
of the order scan. The flag vector never grows in this pass. The
read requirements apply only on the guarded paths that use them. -/

namespace RustM4.Configured.Schedule

open Aeneas.Std katlang_kernel RustM2 materialization.undecided

def visits (it : Iter graph.Instance) (g : graph.Graph) (s : scope.Scopes)
    (f : «structure».Facts) (m : overlay.Map) (c : signature.Selection)
    (known : Vec (Vec graph.Instance)) (base : Usize) (met : Vec Bool) :=
  record_loop1 it g s.levels s.order s.earlier s.start s.regions s.unused s.sites s.properties
    s.captures s.inferred s.excluded s.indexed s.module_reads f m c.finished c.system.units
    c.system.equations c.system.earlier c.system.uses c.system.signatures c.system.conflicts
    c.system.order c.system.rows c.plans c.forms c.bundles c.gates c.cycles c.answers c.refusals
    c.ranges c.rounds c.classifications c.interrupted known base met

def Reads (g : graph.Graph) (s : scope.Scopes) (f : «structure».Facts)
    (m : overlay.Map) (c : signature.Selection) (base : Usize) (i : graph.Instance) : Prop :=
  ∃ l, scope.Scopes.level s i = .ok l ∧
    (base.val < l.region.val → Lifting.blocked c l.region = false →
      ∃ b u, waits g ⟨s,f,m⟩ c i = .ok b ∧ «structure».Facts.summary f i = .ok u)

private theorem store {c : signature.Selection} {base k : Usize}
    {v : Vec graph.Instance} {known : Vec (Vec graph.Instance)} {n : Nat}
    (size : Sizes c base known n) (bound : v.val.length ≤ n + 1) :
    Sizes c base (RustM3.write known k v) (n + 1) := by
  intro j past free w read
  rw [RustM3.write_val] at read
  by_cases same : k.val = j.val - 1
  · have low := (List.getElem?_eq_some_iff.mp read).choose
    rw [List.length_set] at low
    simp [same,low] at read
    subst w
    exact bound
  simp [same] at read
  exact Nat.le_succ_of_le (size j past free w read)

private theorem mark (met : Vec Bool) (unit base : Usize) (b : Bool) (next : Iter graph.Instance) :
    ∃ ys, (if b then do
          let (s,back) ← lift (alloc.vec.Vec.deref_mut met)
          let i ← lift (core.num.Usize.saturating_sub unit base)
          let j ← lift (core.num.Usize.saturating_sub i 1#usize)
          let (o,put) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool) s j
          let z ← match o with
            | none => Result.ok (back (put none))
            | some _ => Result.ok (back (put (some true)))
          Result.ok (z,next)
        else Result.ok (met,next)) = .ok (ys,next) ∧ ys.val.length = met.val.length := by
  cases b
  · exact ⟨_,rfl,rfl⟩
  let k := core.num.Usize.saturating_sub (core.num.Usize.saturating_sub unit base) 1#usize
  have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Bool)
      met.slice k = .ok (met.val[k.val]?,met.slice.set_opt k) := RustM3.update _ _
  simp only [ite_true,lift,bind_ok,uncurry_apply_pair,alloc.vec.Vec.deref_mut]
  rw [edit,bind_ok]
  cases met.val[k.val]? with
  | none => exact ⟨met,by simp [RustM3.Slots.untouched],rfl⟩
  | some _ => exact ⟨RustM3.write met k true,by simp [RustM3.write],by simp [RustM3.write_val]⟩

theorem visits_total {it : Iter graph.Instance} {xs : List graph.Instance}
    {g : graph.Graph} {s : scope.Scopes} {f : «structure».Facts} {m : overlay.Map}
    {c : signature.Selection} {base : Usize} {known : Vec (Vec graph.Instance)}
    {met : Vec Bool} {n : Nat} (tail : Rest it xs)
    (read : ∀ i ∈ xs, Reads g s f m c base i)
    (size : Sizes c base known n) (room : n + xs.length ≤ Usize.max) :
    ∃ out flags, visits it g s f m c known base met = .ok (out,flags) ∧
      flags.val.length = met.val.length := by
  induction xs generalizing it known met n with
  | nil =>
    rw [visits,record_loop1,exhausted tail,bind_ok]
    exact ⟨_,_,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨next,step,rest⟩ := more tail
    obtain ⟨l,get,queries⟩ := read i List.mem_cons_self
    have later := fun j h => read j (List.mem_cons_of_mem i h)
    simp only [List.length_cons] at room
    have skip := ih (met := met) rest later size (by omega)
    rw [visits,record_loop1,step,bind_ok]
    simp only [uncurry_apply_pair]
    rw [get,bind_ok]
    split
    next past =>
      rw [Lifting.refusal_range c,bind_ok]
      cases no : Lifting.blocked c l.region with
      | true => exact skip
      | false =>
        obtain ⟨b,u,waiting,summary⟩ := queries past no
        obtain ⟨ys,update,same⟩ := mark met l.region base b next
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [waiting,bind_ok]
        erw [update,bind_ok]
        simp only [uncurry_apply_pair]
        rw [summary,bind_ok,alloc.vec.Vec.is_empty,bind_ok]
        have again (w : Vec (Vec graph.Instance)) (small : Sizes c base w (n + 1)) :
            ∃ out flags, visits next g s f m c w base ys = .ok (out,flags) ∧
              flags.val.length = met.val.length := by
          rw [←same]
          exact ih rest later small (by omega)
        have unchanged := again known (fun j lt ok v hit => Nat.le_succ_of_le (size j lt ok v hit))
        split
        · exact unchanged
        let k := core.num.Usize.saturating_sub l.region 1#usize
        have edit : core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice
            (Vec graph.Instance)) known.slice k =
            .ok (known.val[k.val]?,known.slice.set_opt k) := RustM3.update _ _
        simp only [alloc.vec.Vec.deref_mut,lift,bind_ok,uncurry_apply_pair]
        rw [edit,bind_ok]
        cases hit : known.val[k.val]? with
        | none =>
          simp only [uncurry_apply_pair,RustM3.Slots.untouched]
          exact unchanged
        | some v =>
          have low := size l.region past no v (by simpa [k,RustM3.sub_val] using hit)
          obtain ⟨w,pushed,add⟩ := RustM2.push v i (by omega)
          simp only [uncurry_apply_pair,pushed,bind_ok]
          exact again (RustM3.write known k w) (store size (by simpa [add] using low))
    next => exact skip

end RustM4.Configured.Schedule
