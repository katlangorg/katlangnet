import Proofs.M4.SourceAnsweringTargets
import Proofs.M4.PostedResult
import Relations.M4.OpenIndex

/-! A pass over the written targets of a body lists exactly the providers that
its targets reach now. What an earlier pass listed, this pass lists again. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure»

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {W : World}
variable {i : graph.Instance} {t : graph.Node}

private theorem Says.exactly {A B : graph.Instance → Prop} {o : Open} (h : Says A B o)
    (sub : ∀ k, A k → B k) {k} (a : A k) : o = .Provider k :=
  h.last (h.found k a) k (sub k a)

private theorem known_reach {loose pub n k} (h : Reach g W loose pub (Known f) i n k) :
    Reach g W loose pub (Poss f) i n k :=
  h.more id (fun _ _ k => k.poss)

/-- The facts after some of the targets: new references and new provider pairs. -/
private def Scanned (f : Facts) (i : graph.Instance) (x : Facts) (ps : alloc.vec.Vec Provider) :
    Prop :=
  ∃ rs P, x = {f with references := rs, offers := {f.offers with provided := P}} ∧ Aligned P ∧
    (∀ a b, Entry P a b () ↔ Entry f.offers.provided a b () ∨
      (a = i ∧ b ∈ ps.val.map Provider.key)) ∧
    ∀ n : Nat, (rs.val[n]?).map (·.resolution) = (f.references.val[n]?).map (·.resolution)

/-- The result of the pass from the list `ps` over the targets `xs`. -/
private def Ran (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts) (i : graph.Instance)
    (ps : alloc.vec.Vec Provider) (xs : List graph.Node)
    (p : Facts × graph.Instance × solve.Changes × alloc.vec.Vec Provider × Bool) : Prop :=
  i = p.2.1 ∧ Scanned f i p.1 p.2.2.2.1 ∧ Opened g s W p.1 ∧
    (p.2.2.2.1.val.map Provider.key).Nodup ∧
    (∀ k ∈ p.2.2.2.1.val.map Provider.key,
      ∃ t, Target g i t ∧ Reach g W false true (Known f) i t k) ∧
    (∀ k ∈ ps.val.map Provider.key, k ∈ p.2.2.2.1.val.map Provider.key) ∧
    ∀ t ∈ xs, ∀ k, Reach g W false true (Known f) i t k → k ∈ p.2.2.2.1.val.map Provider.key

private theorem scanned (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (world_ : world g s f = W) (rooted : Rooted g s)
    (mem : i ∈ s.order.val) (fresh : Fresh g s W f i) :
    ∀ it x c ps seen closed xs, Rest it xs → (∀ t ∈ xs, Target g i t) → Scanned f i x ps →
      Opened g s W x → Lookup.Keys seen ps →
      (∀ k ∈ ps.val.map Provider.key, ∃ t, Target g i t ∧ Reach g W false true (Known f) i t k) →
      Returns (Ran g s W f i ps xs)
        (opens.Facts.providers_loop it x g s i c ps seen closed) := by
  apply opens.Facts.providers_loop.fixpoint_induct g s i
    (motive := fun loop => ∀ it x c ps seen closed xs, Rest it xs → (∀ t ∈ xs, Target g i t) →
      Scanned f i x ps → Opened g s W x → Lookup.Keys seen ps →
      (∀ k ∈ ps.val.map Provider.key, ∃ t, Target g i t ∧ Reach g W false true (Known f) i t k) →
      Returns (Ran g s W f i ps xs)
        (loop it x c ps seen closed))
  · frame_admissible
  intro loop ih it x c ps seen closed xs rest inside scan held keys sound p run
  have before := scan
  obtain ⟨rs,P,rfl,good,pairs,same⟩ := scan
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨rfl,rfl⟩ | ⟨n,ys,rfl,rfl,later⟩
  · cases Result.ok_injective run
    exact ⟨rfl,before,held,keys.unique,sound,fun _ h => h,by simp⟩
  have written := inside n List.mem_cons_self
  have others : ∀ t ∈ ys, Target g i t := fun t h => inside t (List.mem_cons_of_mem _ h)
  obtain ⟨⟨a,y,c1⟩,target,run⟩ := returned run
  obtain ⟨told,opened,us,rfl,more⟩ := targeted
    (f := {f with references := rs, offers := {f.offers with provided := P}})
    aligned indexed table world_ rooted mem written held (fresh.same rfl same) target
  replace told : Says (Reach g W false true (Known f) i n) (Reach g W false true (Poss f) i n) a :=
    told
  have scan : Scanned f i {f with references := us, offers := {f.offers with provided := P}} ps :=
    ⟨us,P,rfl,good,pairs,fun n => (more n).trans (same n)⟩
  have skip : (∀ k, a ≠ .Provider k) → ∀ {closed'},
      loop j {f with references := us, offers := {f.offers with provided := P}} c1 ps seen closed' =
        .ok p → Ran g s W f i ps (n::ys) p := by
    intro none closed' run
    obtain ⟨one,two,three,four,five,six,seven⟩ :=
      ih j _ c1 ps seen closed' ys later others scan opened keys sound p run
    refine ⟨one,two,three,four,five,six,fun t hit k reach => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact absurd (told.exactly (fun _ => known_reach) reach) (none k)
    · exact seven t hit k reach
  cases a <;> try exact skip (by simp) run
  rename_i key
  dsimp only at run
  obtain ⟨⟨flag,seen'⟩,put,run⟩ := returned run
  have unit := Lookup.posted_unit keys.valid put
  have last : ∀ {qs : List graph.Instance}, key ∈ qs → ∀ k,
      Reach g W false true (Known f) i n k → k ∈ qs := by
    intro qs here k reach
    cases told.exactly (fun _ => known_reach) reach
    exact here
  cases flag with
  | false =>
    have same := unit.2.2.2 rfl
    subst seen'
    have here : key ∈ ps.val.map Provider.key := by
      by_contra miss
      exact Bool.false_ne_true (unit.2.1.mpr (fun e => miss ((keys.exactKey _).mp e)))
    obtain ⟨one,two,three,four,five,six,seven⟩ :=
      ih j _ c1 ps seen closed ys later others scan opened keys sound p run
    refine ⟨one,two,three,four,five,six,fun t hit k reach => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact last (six _ here) k reach
    · exact seven t hit k reach
  | true =>
    obtain ⟨qs,append,run⟩ := returned run
    obtain ⟨⟨b,Q⟩,write,run⟩ := returned run
    obtain ⟨next,eq⟩ := keys.appended put append
    obtain ⟨fine,_,entries,_⟩ := Lookup.posted_unit good write
    have all : ∀ k, k ∈ qs.val.map Provider.key ↔ k ∈ ps.val.map Provider.key ∨ k = key := by
      intro k
      rw [eq]
      simp
    have scan' : Scanned f i
        {f with references := us, offers := {f.offers with provided := Q}} qs := by
      refine ⟨us,Q,rfl,fine,fun a b => ?_,fun n => (more n).trans (same n)⟩
      rw [entries,pairs,all]
      tauto
    obtain ⟨one,two,three,four,five,six,seven⟩ :=
      ih j _ c1 qs seen' closed ys later others scan' opened next (by
        intro k hit
        rcases (all k).mp hit with hit | rfl
        · exact sound k hit
        · exact ⟨n,written,told.sound _ rfl⟩) p run
    refine ⟨one,two,three,four,five,fun k hit => six k ((all k).mpr (.inl hit)),
      fun t hit k reach => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · exact last (six _ ((all key).mpr (.inr rfl))) k reach
    · exact seven t hit k reach

/-- What the pass over the targets of one open body changes. -/
structure Listing (g : graph.Graph) (s : scope.Scopes) (W : World) (f : Facts)
    (i : graph.Instance) (x : Facts) : Prop where
  shape : ∃ rs P a ps b, f.summaries.val[i.val]? = some a ∧ a.closed = false ∧
    x = {f with
      references := rs
      offers := {f.offers with provided := P}
      summaries := RustM3.write f.summaries i {a with providers := ps, closed := b}} ∧
    Aligned P ∧ (ps.val.map Provider.key).Nodup ∧
    (∀ a b, Entry P a b () ↔ Entry f.offers.provided a b () ∨
      (a = i ∧ b ∈ ps.val.map Provider.key)) ∧
    (∀ n : Nat, (rs.val[n]?).map (·.resolution) = (f.references.val[n]?).map (·.resolution)) ∧
    ∀ k, k ∈ ps.val.map Provider.key ↔
      ∃ t, Target g i t ∧ Reach g W false true (Known f) i t k
  opened : Opened g s W x

/-- A closed body keeps its list. The list of another body is exact. -/
theorem provided (aligned : Aligned s.properties) (indexed : Lookup.Indexed g s)
    (table : Aligned f.offered) (world_ : world g s f = W) (rooted : Rooted g s)
    (mem : i ∈ s.order.val) (fresh : Fresh g s W f i) (held : Opened g s W f)
    (good : Aligned f.offers.provided) {c x d}
    (run : opens.Facts.providers f g s i c = .ok (x,d)) :
    x = f ∨ Listing g s W f i x := by
  rw [opens.Facts.providers] at run
  obtain ⟨a,sum,run⟩ := returned run
  split at run
  · cases Result.ok_injective run
    exact .inl rfl
  next open_ =>
  right
  obtain ⟨seen,new,run⟩ := returned run
  obtain ⟨b,body,run⟩ := returned run
  obtain ⟨items,row,run⟩ := returned run
  obtain ⟨it,iter,run⟩ := returned run
  obtain ⟨⟨y,i1,c1,ps,flag⟩,loop,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  obtain ⟨⟨q,back⟩,write,run⟩ := returned run
  have final := (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨v,stored,same⟩ := SourceRecording.items_read row
  have body := (Admit.body_iff ..).mp body
  have rest : Rest it v.val := by
    cases Result.ok_injective iter
    rw [← same]
    exact rest_start _
  obtain ⟨_,make,keys⟩ := Lookup.Keys.empty
  cases Result.ok_injective (make.symm.trans new)
  have begin_ : Scanned f i f (alloc.vec.Vec.new _) :=
    ⟨f.references,f.offers.provided,rfl,good,by simp,fun _ => rfl⟩
  obtain ⟨rfl,⟨rs,P,rfl,fine,pairs,res⟩,opened,unique,sound,_,all⟩ :=
    scanned aligned indexed table world_ rooted mem fresh it f c _ _ _ v.val rest
      (fun t hit => ⟨b,v,body,stored,hit⟩) begin_ held keys (by simp) _ loop
  obtain ⟨read,shape⟩ := Lookup.Census.edited write {q with providers := ps, closed := flag}
  have at_ : f.summaries.val[i.val]? = some q := read
  have sum := summary_iff.mp sum
  cases Option.some.inj (at_.symm.trans sum)
  rw [shape] at final
  subst final
  refine ⟨⟨rs,P,a,ps,flag,sum,by simpa using open_,rfl,fine,unique,pairs,res,
    fun k => ⟨sound k,?_⟩⟩,?_⟩
  · rintro ⟨t,⟨b',v',body',stored',hit⟩,reach⟩
    cases Option.some.inj (body'.symm.trans body)
    cases Option.some.inj (stored'.symm.trans stored)
    exact all t hit k reach
  · -- The new list does not change a direct namespace.
    have poss : ∀ b c, Poss {f with
        references := rs
        offers := {f.offers with provided := P}
        summaries := RustM3.write f.summaries i {a with providers := ps, closed := flag}} b c →
        Poss f b c := by
      rintro b c ⟨z,at_,kind⟩
      change (RustM3.write f.summaries i {a with providers := ps, closed := flag}).val[b.val]? =
        some z at at_
      rw [RustM3.write_val,List.getElem?_set] at at_
      split at at_
      · next eq =>
        have same : i = b := UScalar.eq_of_val_eq eq
        subst same
        split at at_
        · cases at_
          exact ⟨a,sum,kind⟩
        · cases at_
      · exact ⟨z,at_,kind⟩
    intro i' mem' t' target' r read live k reach
    exact opened i' mem' t' target' r read live k (reach.more id poss)

end RustM4.Configured.SourceAnswering
