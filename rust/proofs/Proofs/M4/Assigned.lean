import Relations.M4.WrittenLabels
import Proofs.M4.Classes

/-! Existing labels are immutable. Reaching the same rows with a
different depth weight leaves both the catalog and its index unchanged. -/

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s t : admission.written.Shapes}
  {a b i j x : Usize} {l : Labels} {n : Nat}

structure Sound (g : graph.Graph) (a : Slice host.Access) (s : admission.written.Shapes) : Prop where
  catalog : Catalogued s
  accurate : Authentic g a s

def Includes (s t : admission.written.Shapes) :=
  ∀ tag i x, Class s tag i x → Class t tag i x

theorem Includes.same (s) : Includes s s := fun _ _ _ h => h

theorem Includes.thenStep {u} (h : Includes s t) (step : Includes t u) : Includes s u :=
  fun a i x old => step _ _ _ (h a i x old)

theorem Includes.mark (more : Includes s t) (h : Marked t l) : Marked s l :=
  fun a i x old => h a i x (more _ _ _ old)

theorem Includes.keep (more : Includes s t) (h : Known s a i) : Known t a i := by
  obtain ⟨v,f⟩ := h
  exact ⟨v,more a i v f⟩

theorem Includes.part (more : Includes s t) {p : Part} (h : AvailablePart g s p) :
    AvailablePart g t p := by
  cases p with
  | Body i => exact ⟨more.keep h.1,fun b hb kind => more.keep (h.2 b hb kind)⟩
  | Level => trivial
  | _ => exact more.keep h

theorem assigned (ok : Catalogued s) : ∃ l, Marked s l := by
  have choose (tag i : Usize) : ∃ y, ∀ x, Class s tag i x → y = x := by
    obtain ⟨v,_,get⟩ := Ownership.indexed ok.addresses tag i
    exact ⟨v.getD 0#usize,fun x h => by rw [(get _).mpr h];rfl⟩
  choose l all using choose
  exact ⟨l,all⟩

theorem Marked.lookup (h : Marked s l) (source : Known s a i) :
    Class s a i (l a i) := by
  obtain ⟨x,yes⟩ := source
  rwa [h _ _ _ yes]

theorem same_field {k u : catalog.Key} (eq : fields k = fields u) : k = u :=
  identical.mpr (Prod.mk.inj eq)

theorem keep_address (ok : Sound g acc s) {k : catalog.Key}
    (used : Class s a i x) (real : Described g acc s a i k)
    (room : Limit s (1+n)) : admission.written.Shapes.put s a i k = .ok s := by
  have verified := ok.catalog
  obtain ⟨l,h⟩ := assigned verified
  obtain ⟨u,stored,same⟩ := ok.accurate _ _ _ used
  have e := same_field ((real l h).trans (same l h).symm)
  subst k
  obtain ⟨space,free⟩ := room
  obtain ⟨y,added,d,write,_,_,fresh⟩ :=
    RustM3.Names.intern verified.listed u (by omega)
  cases added with
  | true => exact (fresh.1 (List.mem_of_getElem? stored.2)).elim
  | false =>
    change d = s.classes at fresh
    subst d
    obtain ⟨add,t,insert,_,first,what⟩ :=
      Ownership.insert verified.addresses a i y (by omega)
    cases add with
    | true => exact (first.mp rfl ⟨x,used⟩).elim
    | false =>
      change t = s.table at what
      subst t
      simp [admission.written.Shapes.put,write,insert]

end RustM4.Written.Keys
