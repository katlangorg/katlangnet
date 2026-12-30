import Proofs.M4.ProjectionExpression

/-! The argument comparison inspects the actual row slice. Pay for
each successful append with one input position. A rejected slot
does not authorize an out-of-range read of a later argument. -/

namespace RustM4.DeliveryProof

open Aeneas.Std katlang_kernel RustM2

variable {a : Analysis} {n : graph.Node} {m : graph.Member}

theorem Reads.slot (h : Reads a) (atM : m.val < a.program.members.val.length)
    (atN : n.val < a.program.nodes.val.length) (w : syntax.Argument) :
    ∃ r, projection.slot a m n w = .ok r := by
  obtain ⟨e,read,address⟩ := node h.table atN
  obtain ⟨r,plain⟩ := h.expression atM atN w.expression true
  rw [projection.slot,read,bind_ok]
  cases kind : e.term
  case' Spread inner mark =>
    rw [kind] at address
    cases mark
    case some =>
      obtain ⟨v,test⟩ := h.expression atM (spread_link address) w.expression true
      simp only [bind_ok,uncurry_apply_pair,test]
      cases w.spread <;> cases v <;> exact ⟨_,rfl⟩
  all_goals
    simp only [bind_ok,uncurry_apply_pair,plain]
    cases w.spread <;> cases r <;> exact ⟨_,rfl⟩

private abbrev arguments (a : Analysis) (m : graph.Member) (w : Slice syntax.Argument)
    (i : Cursor graph.Node) (v : Vec syntax.Argument) (f : Option source.Limit) :=
  projection.supply_loop i a.deferred a.clause a.admission a.document a.program a.root a.region
    a.prelude a.scopes a.facts a.meter a.map a.selection a.provisional a.structural
    a.modules a.withheld a.reports a.rewrites a.exposure m w v f

theorem Reads.supply (h : Reads a) (atM : m.val < a.program.members.val.length)
    {r : graph.Rows} (atR : r.val < a.program.rows.val.length) (w : Slice syntax.Argument) :
    ∃ result, projection.supply a m r w = .ok result := by
  obtain ⟨actual,items,valid⟩ := rows h.table atR
  simp only [projection.supply,items,bne_iff_ne,ne_eq,eqval,Slice.len_val,
    core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok]
  split
  · exact ⟨_,rfl⟩
  next size =>
    suffices ∃ v, arguments a m w ⟨⟨actual,0⟩,0#usize⟩ (alloc.vec.Vec.new _) none = .ok v by
      obtain ⟨⟨v,f⟩,call⟩ := this
      unfold arguments at call
      rw [call,bind_ok,uncurry_apply_pair]
      cases f <;> exact ⟨_,rfl⟩
    refine combined w (projection.slot a m) (arguments a m w) ?_ ?_ ?_
      (i := ⟨⟨actual,0⟩,0#usize⟩) (rest_start _) (by simpa using size)
      (fun p mem => h.slot atM (valid p mem)) _ _ (by simp)
    · intro i acc f tail
      unfold arguments
      rw [projection.supply_loop,last tail,bind_ok]
      rfl
    · intro i j x acc e get
      unfold arguments
      rw [projection.supply_loop,get,bind_ok]
      rfl
    · intro i j x acc y get atY
      unfold arguments
      rw [projection.supply_loop,get,bind_ok]
      simp [core.option.Option.is_none,fetch,atY]
      congr 1
      funext response
      cases response <;> rfl

end RustM4.DeliveryProof
