import Proofs.M4.SourceAnsweringDirect

/-! Detection, transport and the direct namespace are one step for the
invariant: between them a reference may have inputs and still wait. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

variable {g : graph.Graph} {s t : scope.Scopes} {W : World} {f x y z : Facts} {c d : Changes}
  {i : graph.Instance}

/-- The facts after detection: one body may be complete, or may have inputs. -/
private structure Near (f : Facts) (i : graph.Instance) (x : Facts) : Prop where
  prelude : x.prelude = f.prelude
  offered : x.offered = f.offered
  absent : x.absent = f.absent
  offers : x.offers = f.offers
  refs : ∀ n : Nat, (x.references.val[n]?).map (fun r => (r.resolution,r.open)) =
    (f.references.val[n]?).map fun r => (r.resolution,r.open)
  sums : ∀ n : Nat, n ≠ i.val → (x.summaries.val[n]?).map core = (f.summaries.val[n]?).map core
  own : ∀ b, x.summaries.val[i.val]? = some b → ∃ a, f.summaries.val[i.val]? = some a ∧
    b.providers = a.providers ∧ b.closed = a.closed ∧ b.row = a.row ∧
    b.transparent = a.transparent ∧ b.direct = a.direct ∧ (b.complete = false → a.complete = false)

private theorem Near.calm (h : Near f i y) (k : Calm y x) : Near f i x := by
  refine ⟨k.prelude.trans h.prelude,k.offered.trans h.offered,k.absent.trans h.absent,
    k.offers.trans h.offers,fun n => (k.refs n).trans (h.refs n),
    fun n ne => (k.sums n).trans (h.sums n ne),fun b read => ?_⟩
  obtain ⟨b',old,eq⟩ := k.sum read
  simp only [core,Prod.mk.injEq] at eq
  obtain ⟨a,first,one,two,three,four,five,six⟩ := h.own b' old
  exact ⟨a,first,eq.1.trans one,eq.2.1.trans two,eq.2.2.1.trans three,eq.2.2.2.1.trans four,
    eq.2.2.2.2.2.2.trans five,fun no => six (eq.2.2.2.2.1 ▸ no)⟩

private theorem Near.start (k : Inputs f i y) : Near f i y := by
  rcases k with rfl | ⟨a,b,read,open_,rfl,eq⟩
  · exact ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun _ _ => rfl,
      fun b read => ⟨b,read,rfl,rfl,rfl,rfl,rfl,fun h => h⟩⟩
  · have inside : i.val < f.summaries.val.length := (List.getElem?_eq_some_iff.mp read).1
    refine ⟨rfl,rfl,rfl,rfl,fun _ => rfl,fun n ne => ?_,fun q get => ?_⟩
    · rw [RustM3.write_val,List.getElem?_set_ne (Ne.symm ne)]
    · rw [RustM3.write_val,List.getElem?_set_self inside] at get
      cases Option.some.inj get
      simp only [core,Prod.mk.injEq] at eq
      exact ⟨a,read,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2.2.2,fun _ => open_⟩

/-- A body that keeps its namespace, or still waits for it without inputs. -/
private theorem Near.still (h : Sound g s W f) (k : Near f i x) {b}
    (read : x.summaries.val[i.val]? = some b) (rest : b.direct = .Pending → b.has_input = false) :
    Turned g W f i x := by
  obtain ⟨a,first,one,two,three,four,five,six⟩ := k.own b read
  refine ⟨k.prelude,k.offered,k.absent,k.offers,k.refs,k.sums,a,b,first,read,one,two,three,
    fun _ => five,fun wait => ⟨four,rest wait⟩,fun no => ?_,fun c wait eq => ?_⟩
  · rw [five]
    exact h.own i a first (six no)
  · rw [five,wait] at eq
    cases eq

/-- A waiting body that finds its namespace. -/
private theorem Near.found (k : Near f i y) {b : Summary} {v : Namespace}
    (read : y.summaries.val[i.val]? = some b) (pending : b.direct = .Pending)
    (shape : x = {y with summaries := RustM3.write y.summaries i {b with direct := v}})
    (final : v ≠ .Pending) (closed : b.complete = false → v = .Known i)
    (sound : ∀ c, v = .Known c →
      c = i ∨ ∃ r, b.row = some r ∧ Reach g W true false (Known f) i r c) : Turned g W f i x := by
  obtain ⟨a,first,one,two,three,four,five,six⟩ := k.own b read
  have inside : i.val < y.summaries.val.length := (List.getElem?_eq_some_iff.mp read).1
  subst shape
  refine ⟨k.prelude,k.offered,k.absent,k.offers,k.refs,fun n ne => ?_,a,{b with direct := v},first,
    ?_,one,two,three,fun no => (no (five.symm.trans pending)).elim,fun wait => (final wait).elim,
    fun no => .inr (closed no),fun c _ eq => ?_⟩
  · rw [RustM3.write_val,List.getElem?_set_ne (Ne.symm ne)]
    exact k.sums n ne
  · rw [RustM3.write_val,List.getElem?_set_self inside]
  · rw [← three]
    exact sound c eq

/-- Detection, transport and the direct namespace together turn one body. -/
theorem turning (h : Sound g s W f) (k : Inputs f i y) (calm : Calm y z)
    (good : Aligned t.properties) (same : world g t f = W)
    (run : opens.Facts.direct_namespace z g t i c = .ok (x,d)) : Turned g W f i x := by
  have near := (Near.start k).calm calm
  unfold opens.Facts.direct_namespace at run
  obtain ⟨b,sum,run⟩ := returned run
  have read := summary_iff.mp sum
  obtain ⟨q,wait,run⟩ := returned run
  split at run
  swap
  next no =>
    cases Result.ok_injective run
    refine near.still h read fun pending => ?_
    rw [pending] at wait
    cases Result.ok_injective wait
    exact (no rfl).elim
  next yes =>
  have pending : b.direct = .Pending := by
    cases eq : b.direct <;> rw [eq] at wait <;> cases Result.ok_injective wait <;> trivial
  obtain ⟨a,first,_,_,rows,_,direct,_⟩ := near.own b read
  have bare := h.bare i a first (direct.symm.trans pending)
  have known : ∀ b c, Known z b c → Known f b c := by
    rintro b' c ⟨p,get,eq⟩
    by_cases at_ : b' = i
    · subst at_
      cases Option.some.inj (get.symm.trans read)
      rw [pending] at eq
      cases eq
    · have both := near.sums b'.val (fun e => at_ (UScalar.eq_of_val_eq e))
      rw [get] at both
      cases old : f.summaries.val[b'.val]? with
      | none => simp [old] at both
      | some p' =>
        simp only [old,Option.map_some,Option.some.injEq,core,Prod.mk.injEq] at both
        exact ⟨p',old,both.2.2.2.2.2.2 ▸ eq⟩
  split at run
  next none_ =>
    rw [none_] at rows
    rw [← rows] at bare
    simp at bare
  next row line =>
  obtain ⟨⟨gate,refuse⟩,_,run⟩ := returned run
  obtain ⟨⟨z1,c1,v⟩,find,run⟩ := returned run
  have found : Calm z z1 ∧ (v = .Pending → b.has_input = false) ∧
      (b.complete = false → v = .Pending ∨ v = .Known i) ∧
      ∀ c, v = .Known c → c = i ∨ Reach g W true false (Known f) i row c := by
    have self : Calm z z ∧ (Namespace.Known i = .Pending → b.has_input = false) ∧
        (b.complete = false → Namespace.Known i = .Pending ∨ Namespace.Known i = .Known i) ∧
        ∀ c, Namespace.Known i = .Known c → c = i ∨ Reach g W true false (Known f) i row c :=
      ⟨.refl z,by simp,fun _ => .inr rfl,by rintro c ⟨⟩; exact .inl rfl⟩
    split at find
    · cases Result.ok_injective find
      exact self
    split at find
    · cases Result.ok_injective find
      exact self
    next input =>
    have empty : b.has_input = false := by simpa using input
    have hold : Calm z z ∧ (Namespace.Pending = .Pending → b.has_input = false) ∧
        (b.complete = false → Namespace.Pending = .Pending ∨ Namespace.Pending = .Known i) ∧
        ∀ c, Namespace.Pending = .Known c → c = i ∨ Reach g W true false (Known f) i row c :=
      ⟨.refl z,fun _ => empty,fun _ => .inl rfl,by simp⟩
    split at find
    · next full =>
      obtain ⟨allow,_,find⟩ := returned find
      split at find
      · obtain ⟨⟨v1,z2,c2⟩,walk,find⟩ := returned find
        cases Result.ok_injective find
        refine ⟨calm_row walk,fun _ => empty,fun no => by simp [full] at no,fun c eq => ?_⟩
        have sameZ : world g t z = W := by
          rw [← same,world,world,near.prelude,near.offered]
        rcases row_sound good sameZ (fun e node => h.plain i a row e first (rows ▸ line) node)
          walk c eq with rfl | reach
        · exact .inl rfl
        · exact .inr (reach.more (fun h => h) known)
      · cases Result.ok_injective find
        exact hold
    · cases Result.ok_injective find
      exact hold
  obtain ⟨calm1,input,closed,sound⟩ := found
  obtain ⟨b2,test,run⟩ := returned run
  split at run
  next hold =>
    cases Result.ok_injective run
    have empty : b.has_input = false := by
      cases eq : v <;> rw [eq] at test <;> cases Result.ok_injective test <;>
        first | exact input eq | cases hold
    have near1 := near.calm calm1
    cases now : x.summaries.val[i.val]? with
    | none =>
      have both := calm1.sums i.val
      simp [now,read] at both
    | some b1 =>
      obtain ⟨b',old,eq⟩ := calm1.sum now
      cases Option.some.inj (old.symm.trans read)
      simp only [core,Prod.mk.injEq] at eq
      exact near1.still h now fun _ => eq.2.2.2.2.2.1.trans empty
  next go =>
    have final : v ≠ .Pending := by
      rintro rfl
      cases Result.ok_injective test
      exact go rfl
    obtain ⟨b3,_,run⟩ := returned run
    obtain ⟨z2,miss,run⟩ := returned run
    have calm2 : Calm z z2 := by
      split at miss
      · obtain ⟨_,_,miss⟩ := returned miss
        obtain ⟨_,_,miss⟩ := returned miss
        obtain ⟨⟨_,_⟩,edit,miss⟩ := returned miss
        cases Result.ok_injective miss
        exact calm1.edit edit _ rfl
      · cases Result.ok_injective miss
        exact calm1
    obtain ⟨⟨b4,back⟩,edit,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨now,shape⟩ := Lookup.Census.edited edit {b4 with direct := v}
    obtain ⟨b',old,eq⟩ := calm2.sum now
    cases Option.some.inj (old.symm.trans read)
    simp only [core,Prod.mk.injEq] at eq
    refine (near.calm calm2).found now (eq.2.2.2.2.2.2.trans pending) shape final ?_ ?_
    · intro no
      exact (closed (eq.2.2.2.2.1 ▸ no)).resolve_left final
    · intro c same
      rcases sound c same with same | reach
      · exact .inl same
      · exact .inr ⟨row,eq.2.2.1.trans line,reach⟩

end RustM4.Configured.SourceAnswering
