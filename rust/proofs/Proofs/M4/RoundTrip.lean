import Relations.M4.RoundTrip
import Proofs.M4.PublishMembers

namespace RustM4.Access.Judgment

open Aeneas.Std katlang_kernel KatLang

variable {m : Model} {ctx : NSD.Reader} {shape : Expr → Prop} {e : Expr}
variable {a b : Facts} {i : Slot} {n : Need}

theorem Aligned.position (ok : Aligned m e) {k l : Nat} {x y : Interface}
    (p : m.publicSlots[k]? = some x) (q : m.publicSlots[l]? = some y)
    (id : x.id = y.id) : k = l := by
  apply (List.Nodup.getElem?_inj (i := k) (j := l) (by
    simpa using (List.getElem?_eq_some_iff.mp p).choose) ok.unique).mp
  rw [List.getElem?_map,List.getElem?_map,p,q]
  exact congrArg some id

theorem Aligned.occurrence (ok : Aligned m e) {k : Nat} {x : Interface} {row}
    (p : m.publicSlots[k]? = some x) (q : (memberExposures e)[k]? = some row) :
    Metadata m x row := by
  suffices atIndex : ∀ {xs ys} (k : Nat), List.Forall₂ (Metadata m) xs ys →
      xs[k]? = some x → ys[k]? = some row → Metadata m x row from atIndex k ok.each p q
  intro xs ys k pairs
  induction pairs generalizing k with
  | nil => simp
  | cons h _ ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq]
      rintro rfl rfl
      exact h
    | succ k => exact ih k

theorem Aligned.complete (ok : Aligned m e) {k : Nat} :
    (∃ x, m.publicSlots[k]? = some x) ↔ (∃ r, (memberExposures e)[k]? = some r) := by
  simp only [List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨_,bound,_⟩
    exact ⟨_,by rwa [←ok.each.length_eq],rfl⟩
  rintro ⟨_,bound,_⟩
  exact ⟨_,by rwa [ok.each.length_eq],rfl⟩

theorem Faithful.atOccurrence (same : Faithful m e) {k : Nat} {x : Interface} {row}
    (p : m.publicSlots[k]? = some x) (q : (memberExposures e)[k]? = some row) :
    Metadata m x row ∧ (∀ n, cites m x n row ↔ Reaches m.network x.id n) := by
  refine ⟨same.1.occurrence p q,?_⟩
  intro n
  constructor
  · intro charge
    exact ((same.2 x.id n).mp ⟨(x,k),List.mem_zipIdx_iff_getElem?.mpr p,rfl,row,q,charge⟩).2
  intro reached
  obtain ⟨⟨y,l⟩,atY,id,r,atR,charge⟩ :=
    (same.2 x.id n).mpr ⟨⟨x,List.mem_of_getElem? p,rfl⟩,reached⟩
  have found : m.publicSlots[l]? = some y := List.mem_zipIdx_iff_getElem?.mp atY
  have index : l = k := same.1.position found p id
  subst l
  cases Option.some.inj (found.symm.trans p)
  cases Option.some.inj (atR.symm.trans q)
  exact charge

theorem Charge.justified (h : Charge m a i n) (prior : Justified m a) : Reaches m.network i n := by
  induction h with
  | start seed => exact .seed seed
  | read before edge allow => exact .transfer (prior _ _ before) edge allow
  | via _ _ edge allow ih => exact .transfer ih edge allow

theorem monotone (subset : Included a b) :
    Included (advanceRound m a) (advanceRound m b) := by
  rintro i n ⟨hit,path⟩
  refine ⟨hit,?_⟩
  clear hit
  induction path with
  | start seed => exact .start seed
  | read h edge allow => exact .read (subset _ _ h) edge allow
  | via _ miss edge allow ih => exact .via ih miss edge allow

theorem through (closed : Included (advanceRound m a) a)
    (reachable : Reaches m.network i n) : Charge m a i n := by
  induction reachable with
  | seed h => exact .start h
  | @transfer j i n _ edge allow ih =>
    by_cases publicSlot : exposed m j
    · exact .read (closed j n ⟨publicSlot,ih⟩) edge allow
    exact .via ih publicSlot edge allow

structure Increasing (m : Model) (e : Expr) : Prop where
  valid : Justified m (reported m e)
  grows : Included (reported m e) (advanceRound m (reported m e))

theorem Increasing.step (law : Local m ctx shape) (tree : shape e) (h : Increasing m e) :
    Increasing m (installed ctx e).1 := by
  have keep : Included (reported m e) (reported m (installed ctx e).1) :=
    fun i n r => (law.reads e tree i n).mpr (h.grows i n r)
  constructor
  · intro i n next
    exact ((law.reads e tree i n).mp next).2.justified h.valid
  intro i n next
  exact monotone keep i n ((law.reads e tree i n).mp next)

theorem Increasing.finished (law : Local m ctx shape) (tree : shape e) (h : Increasing m e)
    (same : (memberExposures (installed ctx e).1 == memberExposures e) = true) :
    Faithful m e := by
  have closed : Included (advanceRound m (reported m e)) (reported m e) :=
    fun i n charge => law.extensional e tree same i n ((law.reads e tree i n).mpr charge)
  refine ⟨law.layout e tree,?_⟩
  intro i n
  constructor
  · intro read
    have supported := h.valid i n read
    obtain ⟨⟨x,k⟩,mem,addr,_⟩ := read
    exact ⟨⟨x,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp mem),addr⟩,supported⟩
  rintro ⟨shown,reach⟩
  exact closed _ _ ⟨shown,through closed reach⟩

theorem inDomain (seed : ∀ i n, Holds m.network.ports i n → n ∈ m.binders)
    (reach : Reaches m.network i n) : n ∈ m.binders := by
  induction reach with
  | seed h => exact seed _ _ h
  | transfer _ _ _ ih => exact ih

end RustM4.Access.Judgment
