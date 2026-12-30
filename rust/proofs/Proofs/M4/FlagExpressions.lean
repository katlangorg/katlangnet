import Proofs.M4.FlagBits

/-! A marked expression stops. A fresh mark can enqueue one parent,
or at a root it can also flag an open and forward a holder name.
The latter consumes a reader list from the outstanding allowance. -/

namespace RustM4.FixedMiss

open Aeneas.Std katlang_kernel Ownership RustM2 scope.deferred

variable {g : graph.Graph} {s : scope.Scopes} {c : Clause} {xs : List Mark}
  {used due k : Nat} {n : graph.Node} {r : scope.Occurrence}

private theorem follow {α : Type} {op : Result α} {P : α → Prop}
    {next : α → Result (Clause × scope.Scopes)}
    (head : ∃ x, op = .ok x ∧ P x) (tail : ∀ x, P x → Advances g used due k (next x)) :
    Advances g used due k (Aeneas.Std.bind op next) := by
  obtain ⟨x,run,ok⟩ := head
  rw [run,bind_ok]
  exact tail x ok

private theorem process (routes : Routes g s) (q : Queue g c xs used due)
    (marks : Unmarked s k) (room : due < Usize.max) (space : used + k ≤ Usize.max)
    (read : s.sites.val[n.val]? = some (some r)) :
    Advances g used due k (Clause.expression c s n) := by
  obtain ⟨v,bit,run,atBit,same,remaining⟩ := bit_slot routes marks read
  have access : scope.Scopes.site s n = .ok (some r) := by rw [site_choice,read]; rfl
  have get : core.slice.Slice.get_mut
      (core.slice.index.SliceIndexUsizeSlice Bool) v.slice n =
      .ok (v.val[n.val]?,v.slice.set_opt n) := RustM3.update _ _
  simp only [Clause.expression,access,run,Deferred.reserved,lift,alloc.vec.Vec.deref_mut,
    bind_ok,uncurry_apply_pair,get,atBit]
  cases bit
  case true => exact .skip same q remaining (by simp [marked,RustM3.write])
  change 0 < k ∧ Unmarked (marked s v n) (k-1) at remaining
  obtain ⟨pos,rest⟩ := remaining
  simp only [Bool.false_eq_true,↓reduceIte]
  cases r.parent with
  | some parent =>
    obtain ⟨_,push,ok⟩ := q.push (x := .Expression parent) room trivial
    exact .fresh same (ok.more (Nat.le_succ _) le_rfl) pos rest
      (by simp [push,marked,RustM3.write])
  | none =>
    have inside := (routes.sites n r read).2
    apply follow (P := fun _ => True)
    · cases r.position <;> exact ⟨_,rfl,trivial⟩
    intro opened _
    apply follow (P := fun t => Routes g t ∧ Unmarked t (k-1))
    · cases opened
      · exact ⟨marked s v n,by simp [marked,RustM3.write],same,rest⟩
      obtain ⟨l,atLevel⟩ := Configured.Absent.element (inside.trans_eq same.size.symm)
      let b := {l with opens_module := true}
      refine ⟨locate (marked s v n) r.owner b,?_,same.edit atLevel b rfl,rest.edit atLevel b rfl⟩
      simp only [↓reduceIte]
      have eq := Ownership.edit atLevel
      simp only [marked,RustM3.write] at eq
      rw [eq,bind_ok]
      rfl
    rintro u ⟨valid,left⟩
    obtain ⟨source,lookup,_⟩ := indexed q.sources n 0#usize
    rw [lookup,bind_ok]
    cases source with
    | none =>
      obtain ⟨_,push,ok⟩ := q.push (x := .Body r.owner) room inside
      exact .fresh valid (ok.more (Nat.le_succ _) le_rfl) pos left (by simp [push])
    | some word =>
      obtain ⟨l,stored⟩ := Configured.Absent.element (inside.trans_eq valid.size.symm)
      have level : scope.Scopes.level u r.owner = .ok l := by simp [scope.Scopes.level,fetch,stored]
      obtain ⟨t,w,ys,forward,paid⟩ := q.forward room.le (by omega) u l.region word
      obtain ⟨_,push,ok⟩ := paid.push (x := .Body r.owner) room inside
      exact .fresh (valid.unused w) ok pos (left.unused w) (by simp [level,forward,push])

theorem Queue.expression (routes : Routes g s) (q : Queue g c xs used due)
    (marks : Unmarked s k) (room : due < Usize.max) (space : used + k ≤ Usize.max)
    (n : graph.Node) : Advances g used due k (Clause.expression c s n) := by
  cases address : s.sites.val[n.val]? with
  | none => exact .skip routes q marks (by simp [Clause.expression,site_choice,address])
  | some value =>
    cases value with
    | none => exact .skip routes q marks (by simp [Clause.expression,site_choice,address])
    | some _ => exact process routes q marks room space address

end RustM4.FixedMiss
