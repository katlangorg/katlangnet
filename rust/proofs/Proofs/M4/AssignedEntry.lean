import Proofs.M4.AssignedFields

namespace RustM4.Written.Keys

open Aeneas.Std katlang_kernel RustM2 Structural

variable {g : graph.Graph} {acc : Slice host.Access} {s : admission.written.Shapes}
  {l : Labels} {k : catalog.Key} {n : Nat}

open ParentGraph Admit.Walk
variable {d : Network} {xs : List Part} {root : Part} {order : admission.order.Order}
  {i : graph.Instance} {a : graph.Algorithm} {tag : Usize}

theorem writtenBody {key : graph.Identity} {p : Part} (h : written g p = some (i,key)) :
    p = .Body i ∧ ∃ b, g.bodies.val[i.val]? = some b ∧ b.identity = key ∧
      ∀ native, b.kind ≠ .Native native := by
  cases p <;> try contradiction
  case Body j =>
    cases get : g.bodies.val[j.val]? with
    | none => simp [Admit.Walk.written,get] at h
    | some b =>
      cases kind : b.kind <;> simp [Admit.Walk.written,get,kind] at h <;>
        obtain ⟨rfl,rfl⟩ := h <;> exact ⟨rfl,b,get,rfl,by simp [kind]⟩

theorem formValue (marked : Marked s l) (nonNative : ∀ native, a.kind ≠ .Native native)
    (read : g.bodies.val[i.val]? = some a)
    (haveIt : AvailablePart g s (.Body i)) (ready : Scheduled g s (payload a)) :
    Reading s i a (format l i a) := by
  have user : (a.kind = .Inferred ∨ a.kind = .Written ∨ a.kind = .Branch) →
      Reading s i a (.rows (l 2#usize a.parameters) (l 1#usize a.output)) := by
    intro h
    apply Reading.user h
    · apply labelValue marked
      exact ready (bare (.Patterns a.parameters)) (by rcases h with h|h|h <;> simp [payload,h])
    apply labelValue marked
    exact ready (bare (.Rows a.output false)) (by rcases h with h|h|h <;> simp [payload,h])
  unfold format
  cases kind : a.kind with
  | Inferred => exact user (.inl kind)
  | Written => exact user (.inr (.inl kind))
  | Branch => exact user (.inr (.inr kind))
  | Family => exact .family kind (labelValue marked (haveIt.2 _ read kind))
  | Alias node ref flag =>
    apply Reading.link kind
    apply labelValue marked
    exact ready (rowEdge node) (by simp [payload,kind])
  | Native op => exact False.elim (nonNative op kind)

theorem oneItem {key : graph.Identity} {p : Part}
    (table : Table g d) (here : root ∈ d.nodes) (tour : Tour d [] [root] xs)
    (done : ∀ p ∈ xs, AvailablePart g s p) (marked : Marked s l)
    (mem : p ∈ xs) (get : written g p = some (i,key)) :
    ∃ o, Item g l (i,key) o ∧ Stored g s i o ∧ o.identity = key := by
  obtain ⟨rfl,b,read,same,notNative⟩ := writtenBody get
  have haveIt := done _ mem
  obtain ⟨opens,ready⟩ := childrenReady table here tour done mem read
  exact ⟨⟨i,key,l 3#usize i,l 1#usize b.opens,format l i b⟩,
    ⟨b,read,same,rfl⟩,⟨rfl,b,read,same,labelValue marked haveIt.1,
      labelValue marked opens,formValue marked notNative read haveIt ready⟩,rfl⟩

end RustM4.Written.Keys
