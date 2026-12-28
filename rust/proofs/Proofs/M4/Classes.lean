import Relations.M4.Classes
import Proofs.M4.Keys
import Proofs.M4.Differences

namespace RustM4.Written

open Aeneas.Std katlang_kernel Ownership RustM2

structure Catalogued (s : admission.written.Shapes) : Prop where
  listed : RustM3.Names.Indexed s.classes
  addresses : Aligned s.table

variable {s u v : admission.written.Shapes} {g : graph.Graph} {n : Nat}
  {a b i j : Usize} {k : catalog.Key}

theorem fresh :
    ∃ t, admission.written.Shapes.new = .ok t ∧ Catalogued t ∧
      Limit t Usize.max ∧ ∀ tag x, Available t tag x := by
  obtain ⟨index,get,ok,len,none⟩ := Ownership.empty Usize
  refine ⟨⟨RustM3.Names.blank,index⟩,?_,⟨RustM3.Names.empty,ok⟩,
    ⟨by simp [RustM3.Names.blank],by simp [len]⟩,?_⟩
  · simp [admission.written.Shapes.new,catalog.Catalog.new,get,RustM3.Names.blank]
  rintro tag x ⟨id,stored⟩
  exact nomatch (none _ _ id).mpr stored

theorem equal_classes {x y : Usize} {l} (ok : Catalogued s)
    (left : Holds s a i k x) (right : Holds s b j l y) :
    x = y ↔ SameKey k l := by
  rw [←identical]
  constructor
  · intro eq
    subst y
    exact Option.some.inj (left.2.symm.trans right.2)
  intro eq
  subst l
  exact eqval.mpr ((List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp left.2).choose
    ok.listed.unique).mp (left.2.trans right.2.symm))

theorem stored_unique {l x y} (ok : Catalogued s)
    (left : Holds s a i k x) (right : Holds s a i l y) : x = y ∧ k = l := by
  obtain ⟨_,_,exactAt⟩ := indexed ok.addresses a i
  have eq := Option.some.inj (((exactAt x).mpr left.1).symm.trans ((exactAt y).mpr right.1))
  exact ⟨eq,identical.mpr ((equal_classes ok left right).mp eq)⟩

theorem store (indexed : Catalogued s) (space : Limit s (1+n))
    (ready : Available s a i) (key : catalog.Key) :
    ∃ x t, admission.written.Shapes.put s a i key = .ok t ∧
      Catalogued t ∧ Limit t n ∧ Holds t a i key x ∧ Extends s t ∧
      ∀ b j, Available t b j ↔ Available s b j ∧ (b ≠ a ∨ j ≠ i) := by
  obtain ⟨room,free⟩ := space
  obtain ⟨x,flag,d,write,ok,seen,new⟩ :=
    RustM3.Names.intern indexed.listed key (by omega)
  obtain ⟨fresh,z,add,all,first,more⟩ :=
    Ownership.insert indexed.addresses a i x (by omega)
  cases first.mpr ready
  have updated : z.entries.val = s.table.entries.val ++ [x] ∧
      ∀ a' i' y, Entry z a' i' y ↔ Entry s.table a' i' y ∨
        (a' = a ∧ i' = i ∧ y = x) := more
  have bound : d.keys.val.length ≤ s.classes.keys.val.length + 1 := by
    split at new
    · simp [new.2.2]
    simp [new]
  refine ⟨x,⟨d,z⟩,by simp [admission.written.Shapes.put,write,add],⟨ok,all⟩,
    ⟨by dsimp only;omega,by simp [updated.1];omega⟩,
    ⟨(updated.2 _ _ _).mpr (.inr ⟨rfl,rfl,rfl⟩),seen⟩,?_,?_⟩
  · rintro b j k y ⟨atY,old⟩
    refine ⟨(updated.2 _ _ _).mpr (.inl atY),?_⟩
    change d.keys.val[y.val]? = some k
    split at new
    · rw [new.2.2,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).choose]
      exact old
    rwa [new]
  intro b j
  change (¬∃ v, Entry z b j v) ↔ _
  constructor
  · intro empty
    refine ⟨?_,?_⟩
    · rintro ⟨y,old⟩
      exact empty ⟨y,(updated.2 _ _ _).mpr (.inl old)⟩
    by_cases same : b = a
    · exact .inr (fun eq => empty ⟨x,(updated.2 _ _ _).mpr (.inr ⟨same,eq,rfl⟩)⟩)
    exact .inl same
  rintro ⟨empty,neq⟩ ⟨y,get⟩
  rcases (updated.2 _ _ _).mp get with old|⟨rfl,rfl,_⟩
  · exact empty ⟨y,old⟩
  simp at neq

theorem pairOfKeys {P : Prop} {acc : Slice host.Access} (ok : Catalogued s) (room : Limit s (1+(1+n)))
    (one : Available s 0#usize i) (two : Available s 0#usize j) (ne : i ≠ j)
    (left : admission.written.Shapes.expression s g i = .ok k)
    (read : ∀ t, ∃ l, admission.written.Shapes.expression t g j = .ok l ∧
      (k = l ↔ P)) :
    ∃ t u x y, admission.written.Shapes.visit s g acc (.Expr i) = .ok t ∧
      admission.written.Shapes.visit t g acc (.Expr j) = .ok u ∧ Catalogued u ∧
      Limit u n ∧ admission.written.Shapes.node u i = .ok x ∧
      admission.written.Shapes.node u j = .ok y ∧ (x = y ↔ P) := by
  obtain ⟨x,t,get,first,space,here,_,fresh⟩ := store ok room one k
  obtain ⟨l,right,eq⟩ := read t
  obtain ⟨y,u,step,second,rest,there,keep,_⟩ := store first space
    ((fresh _ _).mpr ⟨two,.inr ne.symm⟩) l
  have hold := keep _ _ _ _ here
  refine ⟨t,u,x,y,?_,?_,second,rest,node second.addresses hold.1,node second.addresses there.1,?_⟩
  · simp [admission.written.Shapes.visit,left,get]
  · simp [admission.written.Shapes.visit,right,step]
  rw [equal_classes second hold there,←identical,eq]

end RustM4.Written
