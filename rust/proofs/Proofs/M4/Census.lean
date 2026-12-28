import Relations.M4.Events
import Proofs.M4.PreludeScope

namespace RustM4.Ownership

open Aeneas.Std katlang_kernel

abbrev Vertices := List scope.Level
abbrev Height := graph.Instance → Nat

def outgoing (vs : Vertices) (i : graph.Instance) := vs[i.val]?.bind scope.Level.parent
def marker (vs : Vertices) (i : graph.Instance) := vs[i.val]?.bind scope.Level.ingress

def Forest (vs : Vertices) (h : Height) : Prop :=
  ∀ i j, outgoing vs i = some j → marker vs j ≠ none ∧ h j < h i

variable {vs : Vertices} {i j : graph.Instance} {h : Height}
variable {g : graph.Graph} {s : scope.Scopes} {p : prelude.Prelude}
variable {base math : graph.Algorithm}

theorem seen {i : graph.Instance} : hasParent s i ↔ marker s.levels.val i ≠ none := by
  unfold marker hasParent
  cases h : s.levels.val[i.val]? <;> simp

theorem Forest.ranked (ok : Forest s.levels.val h) : Ranked s h := by
  constructor
  intro i l read j parent
  obtain ⟨there,lt⟩ := ok i j (by simp [outgoing,read,parent])
  obtain ⟨_,atJ,_⟩ := seen.mpr there
  exact ⟨(List.getElem?_eq_some_iff.mp atJ).choose,lt⟩

theorem Ambient.forest (amb : Ambient s g p base math) (data : Outer g p base math) :
    Forest s.levels.val (rankOf p) := by
  intro i j up
  obtain ⟨l,atLevel,parent⟩ := Option.bind_eq_some_iff.mp up
  have lt := ((amb.ranked data).link i l atLevel j parent).2
  obtain ⟨u,v,eq⟩ := amb.shape
  have bound := (List.getElem?_eq_some_iff.mp data.bindings.1).choose
  have offset := (List.getElem?_eq_some_iff.mp data.module.1).choose
  have key : i = p.math := by
    by_contra miss
    simp [rankOf,miss] at lt
  subst i
  simp [eq,offset] at atLevel
  subst l
  simp [putLevel] at parent
  subst j
  have different : p.math.val ≠ p.owner.val :=
    fun e => data.separate (UScalar.eq_of_val_eq e.symm)
  exact ⟨by simp [marker,eq,different,bound,putLevel],lt⟩

theorem retained {a b : scope.Level} (read : vs[i.val]? = some a)
    (parent : b.parent = a.parent) (label : b.ingress = a.ingress)
    (ok : Forest vs h) : Forest (vs.set i.val b) h := by
  have same {α} (f : scope.Level → Option α) (eq : f b = f a) (j : graph.Instance) :
      (vs.set i.val b)[j.val]?.bind f = vs[j.val]?.bind f := by
    by_cases id : i.val = j.val
    · have bound := (List.getElem?_eq_some_iff.mp read).choose
      rw [←id,read]
      simp [bound,eq]
    simp [id]
  intro j k
  unfold outgoing marker
  rw [same _ parent,same _ label]
  exact ok j k

theorem acquire {l b : scope.Level} (read : vs[i.val]? = some l)
    (openSlot : l.ingress = none) (parent : b.parent = some j)
    (placed : marker vs j ≠ none) (ok : Forest vs h) :
    Forest (vs.set i.val b) (fun d => if d = i then h j + 1 else h d) := by
  have unoccupied : marker vs i = none := by simp [marker,read,openSlot]
  have keep (d) (used : marker vs d ≠ none) :
      d ≠ i ∧ marker (vs.set i.val b) d ≠ none := by
    have ne : d ≠ i := fun e => used (e.symm ▸ unoccupied)
    have diff : i.val ≠ d.val := fun e => ne (UScalar.eq_of_val_eq e.symm)
    exact ⟨ne,by simpa [marker,diff] using used⟩
  intro x y edge
  by_cases same : x = i
  · subst x
    have bound := (List.getElem?_eq_some_iff.mp read).choose
    simp [outgoing,bound,parent] at edge
    subst y
    obtain ⟨ne,active⟩ := keep j placed
    exact ⟨active,by simp [ne]⟩
  have diff : i.val ≠ x.val := fun e => same (UScalar.eq_of_val_eq e.symm)
  obtain ⟨active,lower⟩ := ok x y (by simpa [outgoing,diff] using edge)
  obtain ⟨ne,still⟩ := keep y active
  exact ⟨still,by simpa [ne,same] using lower⟩

end RustM4.Ownership
