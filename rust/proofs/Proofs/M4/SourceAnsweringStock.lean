import Proofs.M4.SourceAnsweringLog
import Proofs.M4.OpenCount
import Proofs.M4.UniqueOffer

/-! An answer about opened names is stored only when it can no longer change:
its level is closed, or the cover has ruled the name out. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».solve

/-- A final answer: the level is closed, or the name is ruled out for it. -/
def Sure (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance) (n : graph.Name)
    (r : Resolution) : Prop :=
  ∃ a, f.summaries.val[i.val]? = some a ∧
    ((a.closed = true ∧ ∃ ms, Lookup.Offers g s f n a.providers.val ms ∧
        r = Lookup.decideAt i true ms) ∨
      (Entry f.absent i n () ∧ r = Lookup.decideAt i true []))

/-- Every public declaration of a name is in the list of its declaring bodies. -/
def Told (g : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop :=
  ∀ (n : graph.Name) v, f.offers.declaring.val[n.val]? = some v →
    v.val.Nodup ∧ ∀ k m, Lookup.Shown g s f k n (some m) → k ∈ v.val

/-- The stored providers, the names that are ruled out and the stored answers. -/
structure Stocked (g : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop where
  provided : Aligned f.offers.provided
  absent : Aligned f.absent
  answers : Aligned f.offers.answers
  lists : ∀ (i : graph.Instance) a, f.summaries.val[i.val]? = some a →
    (Lookup.keys a).Nodup ∧ ∀ k, Entry f.offers.provided i k () ↔ k ∈ Lookup.keys a
  quiet : ∀ (i : graph.Instance) n a, Entry f.absent i n () → f.summaries.val[i.val]? = some a →
    ∀ k ∈ Lookup.keys a, ∀ m, ¬Lookup.Shown g s f k n (some m)
  sure : ∀ i n r, Entry f.offers.answers i n r → Sure g s f i n r

variable {g : graph.Graph} {s t : scope.Scopes} {f x : Facts} {c d : Changes} {i : graph.Instance}
  {n : graph.Name} {r : Resolution}

/-- A public declaration depends on the two tables of declarations alone. -/
theorem shown_same (own : t.properties = s.properties) (other : x.offered = f.offered) {o} :
    Lookup.Shown g s f i n o ↔ Lookup.Shown g t x i n o := by
  constructor <;> intro h <;> cases h with
  | absent miss => exact .absent (by simpa only [own] using miss)
  | first hit member visible => exact .first (by simpa only [own] using hit) member visible
  | later hit member hidden out =>
    exact .later (by simpa only [own] using hit) member hidden (by simpa only [other] using out)

theorem offers_same (own : t.properties = s.properties) (other : x.offered = f.offered)
    {ps : List Provider} {ms} : Lookup.Offers g s f n ps ms ↔ Lookup.Offers g t x n ps ms := by
  constructor <;> intro h
  · induction h with
    | none => exact .none
    | silent miss _ ih => exact .silent ((shown_same own other).mp miss) ih
    | shown hit _ ih => exact .shown ((shown_same own other).mp hit) ih
  · induction h with
    | none => exact .none
    | silent miss _ ih => exact .silent ((shown_same own other).mpr miss) ih
    | shown hit _ ih => exact .shown ((shown_same own other).mpr hit) ih

/-- Providers that do not show the name offer nobody. -/
private theorem offers_none (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) {ps : List Provider}
    (none : ∀ k ∈ ps.map Provider.key, ∀ m, ¬Lookup.Shown g s f k n (some m)) :
    Lookup.Offers g s f n ps [] := by
  induction ps with
  | nil => exact .none
  | cons p ps ih =>
    obtain ⟨o,here⟩ := Lookup.shows aligned indexed table p.key n
    cases o with
    | none => exact .silent here (ih fun k mem => none k (List.mem_cons_of_mem _ mem))
    | some m => exact (none p.key (by simp) m here).elim

theorem Sure.tier (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (h : Stocked g s f) (sure : Sure g s f i n r) :
    Lookup.Tier g s f i n r := by
  obtain ⟨a,read,⟨closed,ms,offers,rfl⟩ | ⟨out,rfl⟩⟩ := sure
  · exact ⟨a,ms,true,read,offers,by simp [closed],rfl⟩
  · exact ⟨a,[],true,read,offers_none aligned indexed table (h.quiet _ _ _ out read),
      by simp [out],rfl⟩

private theorem Stocked.tables (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (told : Told g s f) (h : Stocked g s f) {v}
    (read : f.offers.declaring.val[n.val]? = some v) : Lookup.OpenTables g s f n where
  levels i a get :=
    have lists := h.lists i a get
    ⟨v,read,lists.1,(told _ _ read).1,lists.2,fun k _ => (told _ _ read).2 k⟩
  recorded i r hit := (h.sure i n r hit).tier aligned indexed table h
  provided := h.provided
  answers := h.answers

/-- Every answer that waits for its storage is final. -/
def Clean (g : graph.Graph) (s : scope.Scopes) (f : Facts) (c : Changes) : Prop :=
  ∀ a ∈ c.answers.val, Sure g s f a.level a.name a.found

private theorem Clean.same (h : Clean g s f c) (eq : d.answers = c.answers) : Clean g s f d := by
  simpa only [Clean,eq] using h

theorem Clean.empty (none : c.answers.val = []) : Clean g s f c := by
  simp [Clean,none]

/-- The premises about the tables that a lookup of opened names reads. -/
structure Ready (g : graph.Graph) (s : scope.Scopes) (f : Facts) : Prop where
  properties : Aligned s.properties
  indexed : Lookup.Indexed g s
  offered : Aligned f.offered
  told : Told g s f

/-- A lookup at one level adds at most one answer, and it is final. -/
private theorem Clean.offers (ready : Ready g s f) (h : Stocked g s f) (clean : Clean g s f c)
    (run : opens.Facts.offers f g s i n c = .ok (r,d)) : Clean g s f d := by
  unfold opens.Facts.offers at run
  obtain ⟨o,look,run⟩ := returned run
  cases o with
  | some k =>
    cases Result.ok_injective run
    exact clean
  | none =>
    obtain ⟨a,summary,run⟩ := returned run
    obtain ⟨closed,state,run⟩ := returned run
    obtain ⟨c1,wait,run⟩ := returned run
    obtain ⟨⟨k,c2⟩,count,run⟩ := returned run
    obtain ⟨b,within,run⟩ := returned run
    have read := summary_iff.mp summary
    have same : c1.answers = c.answers := by
      split at wait
      · cases Result.ok_injective wait
        rfl
      · exact waited rfl _ wait
    have final : closed = true → a.closed = true ∨ Entry f.absent i n () := by
      intro yes
      split at state
      next shut => exact .inl shut
      next =>
        obtain ⟨q,get,state⟩ := returned state
        cases Result.ok_injective state
        obtain ⟨u,eq⟩ := Option.isSome_iff_exists.mp (by simpa using yes)
        cases u
        obtain ⟨out,got,exactly⟩ := Ownership.indexed h.absent i n
        cases Result.ok_injective (got.symm.trans get)
        exact .inr ((exactly _).mp eq)
    have known : ∃ v, f.offers.declaring.val[n.val]? = some v := by
      unfold opens.Facts.count opens.Facts.breadth at count
      obtain ⟨_,count,_⟩ := returned count
      obtain ⟨_,_,count⟩ := returned count
      obtain ⟨_,count,_⟩ := returned count
      unfold opens.Offers.impl.declaring at count
      obtain ⟨o,count,rest⟩ := returned count
      cases o with
      | none => simp at rest
      | some v => exact ⟨v,item_read count⟩
    obtain ⟨v,known⟩ := known
    obtain ⟨_,ms,k',d',_,_,offers,found,bill,paid⟩ := Lookup.search ready.properties ready.indexed
      ready.offered (h.tables ready.properties ready.indexed ready.offered ready.told known) read c1
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Result.ok_injective (found.symm.trans count))
    have kept : Clean g s f d' := clean.same (bill.log.trans same)
    split at run
    swap
    · cases Result.ok_injective run
      exact kept
    next paidAt =>
    have enough : d'.reads.val ≤ d'.allowance.val := by
      unfold Changes.within at within
      cases Result.ok_injective within
      simpa [UScalar.le_equiv] using paidAt
    obtain ⟨r,answer,run⟩ := returned run
    split at run
    swap
    · cases Result.ok_injective run
      exact kept
    next shut =>
    obtain ⟨e,_,run⟩ := returned run
    split at run
    swap
    · cases Result.ok_injective run
      exact kept
    obtain ⟨w',push,run⟩ := returned run
    cases Result.ok_injective run
    intro q mem
    change q ∈ w'.val at mem
    rw [appended push,List.mem_append,List.mem_singleton] at mem
    rcases mem with mem | rfl
    · exact kept q mem
    have value : r = Lookup.decideAt i true ms := by
      rw [paid enough] at answer
      match ms with
      | [] => simpa [Lookup.tally,Lookup.decideAt,shut,eq_comm] using answer
      | [m] => simpa [Lookup.tally,Lookup.decideAt,shut,eq_comm] using answer
      | _::_::_ => simpa [Lookup.tally,Lookup.decideAt,shut,eq_comm] using answer
    refine ⟨a,read,?_⟩
    rcases final shut with shut | out
    · exact .inl ⟨shut,ms,offers,value⟩
    · refine .inr ⟨out,?_⟩
      have silent := offers_none ready.properties ready.indexed ready.offered
        (h.quiet _ _ _ out read)
      rw [value,offers.unique ready.properties ready.offered silent]

private theorem Clean.levels {o : Option graph.Instance} {b : Bool} (ready : Ready g s f)
    (h : Stocked g s f) (clean : Clean g s f c) :
    Returns (fun p => Clean g s f p.2) (opens.Facts.opened_loop o f g s n c b) := by
  suffices all : ∀ o c b, Clean g s f c →
      Returns (fun p => Clean g s f p.2) (opens.Facts.opened_loop o f g s n c b) from
    all _ _ _ clean
  apply opens.Facts.opened_loop.fixpoint_induct f g s n
    (motive := fun loop => ∀ o c b, Clean g s f c →
      Returns (fun p => Clean g s f p.2) (loop o c b))
  · frame_admissible
  intro loop ih o c b clean x run
  dsimp only at run
  cases o with
  | none =>
    dsimp only at run
    split at run <;> cases Result.ok_injective run <;> exact clean
  | some i =>
    obtain ⟨⟨b1,c1⟩,pay,run⟩ := returned run
    have clean1 : Clean g s f c1 := clean.same (charged rfl _ pay)
    simp only [uncurry_apply_pair] at run
    split at run
    swap
    · cases Result.ok_injective run
      exact clean1
    obtain ⟨⟨r,c2⟩,look,run⟩ := returned run
    have clean2 : Clean g s f c2 := clean1.offers ready h look
    simp only [uncurry_apply_pair] at run
    split at run
    all_goals first
      | (split at run <;> cases Result.ok_injective run <;> exact clean2)
      | (obtain ⟨_,_,run⟩ := returned run
         exact ih _ _ _ clean2 _ run)

/-- A lookup of an opened name adds only final answers. -/
theorem Clean.opened (ready : Ready g s f) (h : Stocked g s f) (clean : Clean g s f c)
    (run : opens.Facts.opened f g s i n c = .ok (r,d)) : Clean g s f d :=
  clean.levels ready h _ run

/-- The resolution of a name adds only final answers. -/
theorem Clean.resolve {k : scope.Chain} (ready : Ready g s f) (h : Stocked g s f)
    (clean : Clean g s f c) (run : queries.Facts.resolve f g s i n k c = .ok (r,d)) :
    Clean g s f d := by
  unfold queries.Facts.resolve at run
  obtain ⟨o,_,run⟩ := returned run
  cases o with
  | some o =>
    dsimp only at run
    split at run
    · cases Result.ok_injective run
      exact clean
    · obtain ⟨_,_,run⟩ := returned run
      split at run
      · split at run <;> cases Result.ok_injective run <;> exact clean
      · cases Result.ok_injective run
        exact clean
  | none =>
    obtain ⟨⟨p,c1⟩,gain,run⟩ := returned run
    have clean1 : Clean g s f c1 := clean.same (gains rfl _ gain)
    obtain ⟨_,_,run⟩ := returned run
    split at run
    · split at run <;> cases Result.ok_injective run <;> exact clean1
    obtain ⟨⟨r1,c2⟩,look,run⟩ := returned run
    have clean2 : Clean g s f c2 := clean1.opened ready h look
    split at run
    · obtain ⟨_,_,run⟩ := returned run
      split at run <;> cases Result.ok_injective run <;> exact clean2
    · cases Result.ok_injective run
      exact clean2

/-- The facts differ from `f` in their references and in their stored answers,
and each answer is final. -/
def Stores (g : graph.Graph) (s : scope.Scopes) (f x : Facts) : Prop :=
  ∃ rs t, x = {f with references := rs, offers := {f.offers with answers := t}} ∧ Aligned t ∧
    ∀ i n r, Entry t i n r → Sure g s f i n r

theorem Stocked.stores (h : Stocked g s f) : Stores g s f f := ⟨_,_,rfl,h.answers,h.sure⟩

private theorem Stores.sure (h : Stores g s f x) : Sure g s f i n r ↔ Sure g s x i n r := by
  obtain ⟨rs,t,eq,_,_⟩ := h
  have other : x.offered = f.offered := by rw [eq]
  have sums : x.summaries = f.summaries := by rw [eq]
  have out : x.absent = f.absent := by rw [eq]
  unfold Sure
  simp only [sums,out,offers_same (t := s) rfl other]

theorem Stores.stocked (h : Stocked g s f) (k : Stores g s f x) : Stocked g s x := by
  have sure : ∀ {i n r}, Sure g s f i n r ↔ Sure g s x i n r := k.sure
  obtain ⟨rs,t,eq,aligned,all⟩ := k
  have other : x.offered = f.offered := by rw [eq]
  refine ⟨by rw [eq]; exact h.provided,by rw [eq]; exact h.absent,by rw [eq]; exact aligned,
    by rw [eq]; exact h.lists,?_,?_⟩
  · intro i n a out read k mem m show_
    rw [eq] at out read
    exact h.quiet i n a out read k mem m ((shown_same rfl other).mpr show_)
  · intro i n r entry
    rw [eq] at entry
    exact sure.mp (all i n r entry)

theorem Stores.ready (h : Ready g s f) (k : Stores g s f x) : Ready g s x := by
  obtain ⟨rs,t,eq,_,_⟩ := k
  have other : x.offered = f.offered := by rw [eq]
  refine ⟨h.properties,h.indexed,by rw [other]; exact h.offered,?_⟩
  intro n v read
  rw [eq] at read
  obtain ⟨once,all⟩ := h.told n v read
  exact ⟨once,fun k m show_ => all k m ((shown_same rfl other).mpr show_)⟩

theorem Stores.clean (h : Stores g s f x) : Clean g s f c ↔ Clean g s x c := by
  simp only [Clean,h.sure]

private theorem keeping {k : Usize} (base : Stores g s f x) (clean : Clean g s f c) :
    Returns (fun p => Stores g s f p.1 ∧ p.1.references = x.references)
      (opens.Facts.keep_loop x c k) := by
  generalize at_ : x.references = rs
  suffices all : ∀ x c k, x.references = rs → Stores g s f x → Clean g s f c →
      Returns (fun p => Stores g s f p.1 ∧ p.1.references = rs) (opens.Facts.keep_loop x c k) from
    all _ _ _ at_ base clean
  apply opens.Facts.keep_loop.fixpoint_induct (motive := fun loop => ∀ x c k, x.references = rs →
    Stores g s f x → Clean g s f c → Returns (fun p => Stores g s f p.1 ∧ p.1.references = rs)
      (loop x c k))
  · frame_admissible
  intro loop ih x c k at_ base clean y run
  dsimp only at run
  obtain ⟨o,read,run⟩ := returned run
  have hit := item_read read
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨base,at_⟩
  | some a =>
    obtain ⟨⟨b,u⟩,put,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨qs,t,rfl,aligned,sure⟩ := base
    obtain ⟨fine,inside⟩ := entry_inserted aligned put
    refine ih _ _ _ ?_ ⟨qs,u,rfl,fine,?_⟩ ?_ y run
    · exact at_
    · intro i n r entry
      rcases inside _ _ _ entry with old | ⟨rfl,rfl,rfl⟩
      · exact sure _ _ _ old
      · exact clean a (List.mem_of_getElem? hit)
    · exact clean

/-- The stored answers of a record are final. -/
theorem Stores.keep {y : Facts} (h : Stores g s f x) (clean : Clean g s f c)
    (run : opens.Facts.keep x c = .ok (y,d)) :
    Stores g s f y ∧ y.references = x.references ∧ d.answers.val = [] := by
  have last := stored _ run
  unfold opens.Facts.keep at run
  obtain ⟨⟨f1,b,v,r,l,a,k,i⟩,walk,run⟩ := returned run
  have all := keeping h clean _ walk
  simp only [uncurry_apply_pair] at run
  split at run <;> cases Result.ok_injective run <;> exact ⟨all.1,all.2,last⟩

end RustM4.Configured.SourceAnswering
