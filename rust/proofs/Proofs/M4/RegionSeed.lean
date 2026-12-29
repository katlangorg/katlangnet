import Proofs.M4.RegionJoin
import Proofs.M4.HeadInsertion
import Proofs.M4.AliasNames

namespace RustM4.HostRules.Regions

open Aeneas.Std katlang_kernel RustM2 Structural Ownership ParentGraph
open Admit.Walk (Table Surveyed)

variable {g : graph.Graph} {d : Network} {root p : Part} {s : Order}
    {l : Option graph.Instance} {u : Group} {n : graph.Name} {m : Meter}
    {r : Store} {xs : List Part} {ns : List graph.Name}

def OpenAt (d : Network) (root p : Part) := p ∈ d.nodes ∧ Reached d root p

theorem declares (sv : Surveyed g d root s) (there : OpenAt d root p) :
    ∀ i, level p = some i → Declares g s.members i := by
  intro i eq
  cases p <;> simp only [level,reduceCtorEq,Option.some.injEq] at eq
  subst i
  exact sv.names _ ⟨_,there.2,rfl⟩

theorem initial_read {i : graph.Instance} (table : Table g d)
    {links : Aliases} (tracked : Tracks g links)
    (here : preflight.Part.Body i ∈ d.nodes) :
    ∃ o, admission.regions.dependency g links i = .ok o ∧
      ∀ n, o = some n ↔ FromAlias g n (.Body i) := by
  have kids := table.read _ here
  generalize eq : d.children (.Body i) = es at kids
  cases kids with
  | @body _ a ms read props size =>
    cases shape : a.kind with
    | Alias t ref flag =>
      have edge : rowEdge t ∈ d.children (.Body i) := by
        simp [eq,bodyEdges,contents,payload,shape]
      have child := table.closed _ here _ edge
      obtain ⟨o,run,first⟩ := Admit.Walk.leading_name read shape table child
      obtain ⟨_,_,_,path,_⟩ := Admit.Walk.alias_path table child
      obtain ⟨e,get⟩ := path.start
      have row := (Admit.expr_iff g t e).mpr get
      have rule (n) : FromAlias g n (.Body i) ↔ o = some n ∧ Needs g t n := by
        simp [FromAlias,target,body,read,shape,first]
      by_cases bare : ∃ k, e.term = .Read k
      · obtain ⟨k,form⟩ := bare
        have answer := (first k).mpr ⟨t,[],e,.head get (by simp [form]),get,form⟩
        have active : Needs g t k ↔ MayContinue g k := by
          exact ⟨fun h => h e get form,fun h _ _ _ => h⟩
        obtain ⟨hit,getName,found⟩ := indexed tracked.ok k 0#usize
        have matched := (found ()).trans (tracked.exactNames k)
        cases hit with
        | none =>
          have missing : ¬MayContinue g k := fun h => by cases matched.mpr h
          refine ⟨none,by simp [admission.regions.dependency,(Admit.body_iff ..).mpr read,
            shape,row,form,getName,core.option.Option.is_none],?_⟩
          intro n
          rw [rule,answer]
          constructor
          · simp
          rintro ⟨same,yes⟩
          cases same
          exact (missing (active.mp yes)).elim
        | some x =>
          have yes : Needs g t k := active.mpr (matched.mp (by cases x;rfl))
          refine ⟨o,by simp [admission.regions.dependency,(Admit.body_iff ..).mpr read,
            shape,row,form,getName,core.option.Option.is_none,run],?_⟩
          intro n
          rw [rule,answer]
          exact ⟨fun same => ⟨same,by cases same;exact yes⟩,And.left⟩
      have keep (n) : Needs g t n := by
        intro a' get' form
        cases get.symm.trans get'
        exact (bare ⟨n,form⟩).elim
      refine ⟨o,?_,by simp [rule,keep]⟩
      cases h : e.term <;>
        simp [admission.regions.dependency,(Admit.body_iff ..).mpr read,shape,row,h,run]
      exact (bare ⟨_,h⟩).elim
    | _ =>
      exact ⟨none,by simp [admission.regions.dependency,admission.order.alias_head,
        (Admit.body_iff ..).mpr read,shape],by simp [FromAlias,target,body,read,shape]⟩

def seed (u : Group) (g : graph.Graph) (s : Order) (links : Aliases)
    (m : Meter) (l : Option graph.Instance) :
    Result (Meter × Group) := do
  match l with
  | none => .ok (m,u)
  | some i =>
    let head ← admission.regions.dependency g links i
    match head with
    | none => .ok (m,u)
    | some a =>
      let (b,w) ← budget.Meter.spend m 1#usize
      let v ← if b then admission.regions.Union.add u s a else .ok u
      .ok (w,v)

theorem seeded (table : Table g d) (sv : Surveyed g d root s)
    {links : Aliases} (tracked : Tracks g links)
    (here : OpenAt d root p) (h : Packed g d root (level p) u)
    (empty : u.names.val = []) (m : Meter) :
    ∃ w v, seed u g s links m (level p) = .ok (w,v) ∧ Advances m w ∧ Packed g d root (level p) v ∧
      (w.failure = none → ∀ n, FromAlias g n p → n ∈ v.names.val ∨ Hidden g (level p) n) ∧
      (∀ n ∈ v.names.val, FromAlias g n p ∧ ¬ Hidden g (level p) n) := by
  cases p
  case Body i =>
    obtain ⟨o,get,first⟩ := initial_read table tracked here.1
    cases o with
    | none =>
      exact ⟨m,u,by simp [seed,level,get],.refl _,h,by simp [←first],by simp [empty]⟩
    | some a =>
      have used : Used g d root a := ⟨_,here.1,here.2,(first _).mp rfl⟩
      obtain ⟨b,w,run,billed,_,iff⟩ := charged m 1#usize
      cases b with
      | false =>
        exact ⟨w,u,by simp [seed,level,get,run],billed,h,
          fun clean => (Bool.false_ne_true (iff.mpr clean)).elim,by simp [empty]⟩
      | true =>
        obtain ⟨v,read,valid,names⟩ := add table sv.members (declares sv here) h used
        refine ⟨w,v,by simp [seed,level,get,run,read],billed,valid,?_,?_⟩
        · intro _ n hit
          cases Option.some.inj ((first n).mpr hit)
          by_cases no : Hidden g (level (.Body i)) a
          · exact .inr no
          exact .inl ((names _).mpr (.inr ⟨rfl,no⟩))
        intro n mem
        rcases (names n).mp mem with old|⟨rfl,free⟩
        · simp [empty] at old
        exact ⟨(first _).mp rfl,free⟩
  all_goals exact ⟨m,u,rfl,.refl _,h,by simp [FromAlias],by simp [empty]⟩

def Folded (g : graph.Graph) (r : Store) (p : Part) (es : List Arc) (u v : Group) : Prop :=
  (∀ a ∈ u.names.val, a ∈ v.names.val) ∧
    (∀ e ∈ es, ∀ n, Free r e.part n → n ∈ v.names.val ∨ Hidden g (level p) n) ∧
    ∀ n ∈ v.names.val, n ∈ u.names.val ∨
      (¬ Hidden g (level p) n ∧ ∃ e ∈ es, Free r e.part n)

/-- A slot already folded contributes no new visible name. Different child
parts can name that same slot. Losing the meter invalidates the coverage
claim, while the key table and the bound still hold. -/
private def Covered (g : graph.Graph) (r : Store) (p : Part) (m : Meter) (u : Group)
    (t : scope.Index Unit) : Prop :=
  m.failure = none → ∀ k ns, Entry t k 0#usize () → Row r k ns →
    ∀ a ∈ ns, a ∈ u.names.val ∨ Hidden g (level p) a

private theorem nextRow (table : Table g d) (sv : Surveyed g d root s) (here : OpenAt d root p)
    (h : Packed g d root (level p) u) {t : scope.Index Unit} (ok : Aligned t)
    (room : t.entries.val.length < Usize.max) (before : Covered g r p m u t)
    {k : Usize} {names : Slice graph.Name} (atSlot : Row r k names.val)
    (src : ∀ a ∈ names.val, Used g d root a) :
    ∃ b : Bool, ∃ t' v w, scope.Index.insert t k 0#usize () = .ok (b,t') ∧
      (if b then admission.regions.Union.join u s names m else .ok (u,m)) = .ok (v,w) ∧
      Aligned t' ∧ t'.entries.val.length ≤ t.entries.val.length + 1 ∧
      Advances m w ∧ Packed g d root (level p) v ∧ Covered g r p w v t' ∧
      (w.failure = none → ∀ a, a ∈ v.names.val ↔ a ∈ u.names.val ∨
        a ∈ names.val ∧ ¬Hidden g (level p) a) := by
  obtain ⟨b,t',put,valid,fresh,update⟩ := Ownership.insert ok k 0#usize () room
  cases b with
  | false =>
    have same : t' = t := update
    subst t'
    have hit : Entry t k 0#usize () := by
      by_contra miss
      cases fresh.mpr (by rintro ⟨⟨⟩,yes⟩; exact miss yes)
    refine ⟨false,t,u,m,put,rfl,ok,Nat.le_succ _,.refl _,h,before,?_⟩
    intro clean a
    refine ⟨.inl,?_⟩
    rintro (old|⟨mem,vis⟩)
    · exact old
    exact (before clean _ _ hit atSlot a mem).resolve_right vis
  | true =>
    simp only [↓reduceIte] at update
    obtain ⟨v,w,run,adv,packed,joined⟩ := join table sv.members (declares sv here) h names src m
    refine ⟨true,t',v,w,put,run,valid,by simp [update.1],adv,packed,?_,joined⟩
    intro clean j ns hit stored a mem
    rcases (update.2 j _ ()).mp hit with old|⟨rfl,_,_⟩
    · exact (before (adv.clean clean) j ns old stored a mem).imp_left fun x =>
        (joined clean a).mpr (.inl x)
    have listed : a ∈ names.val := by rwa [atSlot.same stored]
    by_cases closed : Hidden g (level p) a
    · exact .inr closed
    exact .inl ((joined clean a).mpr (.inr ⟨listed,closed⟩))

private theorem gather_from (table : Table g d) (sv : Surveyed g d root s) (here : OpenAt d root p)
    (ok : Storage g d root r xs) (h : Packed g d root (level p) u)
    {es : List Arc} {i : Usize} (all : ∀ e ∈ es, e.part ∈ xs)
    (tail : (d.children p).drop i.val = es) (lim : i.val ≤ (d.children p).length) (m : Meter)
    {t : scope.Index Unit} (aligned : Aligned t) (cap : t.entries.val.length ≤ i.val)
    (covered : Covered g r p m u t) :
    ∃ w v, admission.regions.Regions.union_loop r g s p m u t i = .ok (w,v) ∧ Advances m w ∧
      Packed g d root (level p) v ∧ (w.failure = none → Folded g r p es u v) := by
  induction es generalizing i m u t with
  | nil =>
    have last : (d.children p)[i.val]? = none := List.getElem?_eq_none (by simpa using tail)
    refine ⟨m,u,?_,.refl _,h,fun _ => ⟨fun _ a => a,by simp,fun _ a => .inl a⟩⟩
    rw [admission.regions.Regions.union_loop,child (table.read _ here.1),last,bind_ok]
  | cons e es ih =>
    have gt : i.val < (d.children p).length := by
      have := congrArg List.length tail
      simp at this
      omega
    rw [List.drop_eq_getElem_cons gt] at tail
    obtain ⟨hd,tl⟩ := List.cons.inj tail
    have get : (d.children p)[i.val]? = some e := by simp [gt,hd]
    obtain ⟨k,ns,atEdge,src⟩ := ok.source _ (all _ List.mem_cons_self)
    obtain ⟨v,read,eq⟩ := atEdge.names ok.ok
    subst ns
    have room : t.entries.val.length < Usize.max := by
      have := table.bounded _ here.1
      omega
    obtain ⟨fresh,t',u',m',put,step,valid,bound,adv,packed,still,joined⟩ :=
      nextRow table sv here h aligned room covered atEdge.2 src
    let j := core.num.Usize.saturating_add i 1#usize
    have inc : j.val = i.val + 1 := RustM3.add_val _ _ (by
      have := table.bounded _ here.1
      simp
      omega)
    obtain ⟨w,out,run,more,final,proof⟩ := ih packed (i := j)
      (fun a mem => all a (List.mem_cons_of_mem _ mem)) (by rwa [inc]) (by omega) m'
      valid (by omega) still
    refine ⟨w,out,?_,adv.trans more,final,?_⟩
    · rw [admission.regions.Regions.union_loop,child (table.read _ here.1),get,bind_ok]
      cases fresh <;> simp only [↓reduceIte,Bool.false_eq_true] at step
      · cases Result.ok_injective step
        simpa [atEdge.place ok.ok,put,lift,j] using run
      · simp [atEdge.place ok.ok,put,read,step,lift]
        exact run
    intro clean
    have carry := proof clean
    have added := joined (more.clean clean)
    refine ⟨fun a mem => carry.1 a ((added a).mpr (.inl mem)),?_,?_⟩
    · intro a mem n hit
      rcases List.mem_cons.mp mem with rfl|old
      · by_cases hidden : Hidden g (level p) n
        · exact .inr hidden
        exact .inl (carry.1 n ((added n).mpr (.inr ⟨(atEdge.free ok.ok).mp hit,hidden⟩)))
      exact carry.2.1 a old n hit
    intro n mem
    rcases carry.2.2 n mem with earlier|⟨visible,c,step,hit⟩
    · rcases (added n).mp earlier with original|⟨first,visible⟩
      · exact .inl original
      exact .inr ⟨visible,e,List.mem_cons_self,(atEdge.free ok.ok).mpr first⟩
    exact .inr ⟨visible,c,List.mem_cons_of_mem _ step,hit⟩

theorem gather (table : Table g d) (sv : Surveyed g d root s) (here : OpenAt d root p)
    (ok : Storage g d root r xs) (h : Packed g d root (level p) u)
    {es : List Arc} {i : Usize} (all : ∀ e ∈ es, e.part ∈ xs)
    (tail : (d.children p).drop i.val = es) (lim : i.val ≤ (d.children p).length) (m : Meter) :
    ∃ t w v, scope.Index.new Unit = .ok t ∧
      admission.regions.Regions.union_loop r g s p m u t i = .ok (w,v) ∧ Advances m w ∧
      Packed g d root (level p) v ∧ (w.failure = none → Folded g r p es u v) := by
  obtain ⟨t,run,ok',blank,absent⟩ := Ownership.empty Unit
  have none : Covered g r p m u t := by
    intro _ k _ hit
    exact nomatch (absent k 0#usize ()).mpr hit
  obtain ⟨w,v,read,bill,pack,fold⟩ :=
    gather_from table sv here ok h all tail lim m ok' (by simp [blank]) none
  exact ⟨t,w,v,run,read,bill,pack,fold⟩

end RustM4.HostRules.Regions
