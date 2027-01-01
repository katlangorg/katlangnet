import Proofs.M4.SourceAnsweringSets
import Proofs.M4.SourceAnsweringSound

/-! The paths of a cover. A path of the cover finds every body that the path
finds under any namespaces which the cover holds for the bodies that it has
read. Nothing is said about a path that ran out of its allowance. -/

namespace RustM4.Configured.SourceAnswering

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership Access.Root
open katlang_kernel.«structure» katlang_kernel.«structure».agreement
open katlang_kernel.«structure».solve (Changes)

/-- The log is within its allowance, so every reservation was granted. -/
def Fit (c : Changes) : Prop := c.reads.val ≤ c.allowance.val

/-- A log that continues another one. -/
structure Onward (c d : Changes) : Prop where
  allowance : d.allowance = c.allowance
  reads : c.reads.val ≤ d.reads.val
  deps : ∀ a ∈ c.dependencies.val, a ∈ d.dependencies.val

variable {g : graph.Graph} {s : scope.Scopes} {f : Facts} {cover : Cover}
  {path : agreement.Path} {i b : graph.Instance} {n : graph.Node} {c d e : Changes}
  {r q : agreement.Set}

theorem Onward.refl : Onward c c := ⟨rfl,le_rfl,fun _ h => h⟩

theorem Onward.trans (h : Onward c d) (k : Onward d e) : Onward c e :=
  ⟨k.allowance.trans h.allowance,h.reads.trans k.reads,fun a mem => k.deps a (h.deps a mem)⟩

theorem Onward.fit (h : Onward c d) (fit : Fit d) : Fit c := by
  have one := h.reads
  have two := h.allowance
  unfold Fit at *
  rw [two] at fit
  omega

theorem waiting (run : solve.Changes.wait c i = .ok d) : Onward c d ∧ i ∈ d.dependencies.val := by
  rw [solve.Changes.wait] at run
  obtain ⟨v,push,run⟩ := returned run
  cases Result.ok_injective run
  have eq := appended push
  refine ⟨⟨rfl,le_rfl,fun a mem => ?_⟩,?_⟩
  · dsimp only
    rw [eq]
    exact List.mem_append_left _ mem
  · dsimp only
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self

private theorem more (x y : Usize) : x.val ≤ (core.num.Usize.saturating_add x y).val := by
  have bound := x.hBounds
  simp only [core.num.Usize.saturating_add,UScalar.saturating_add,UScalar.val,UScalar.max,
    BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [UScalar.val] at bound
  omega

theorem reserving {k : Usize} {yes : Bool} (run : solve.Changes.reserve c k = .ok (yes,d)) :
    Onward c d ∧ (Fit d → yes = true) := by
  rw [solve.Changes.reserve] at run
  obtain ⟨t,add,run⟩ := returned run
  cases Result.ok_injective add
  obtain ⟨y,within,run⟩ := returned run
  rw [solve.Changes.within] at within
  cases Result.ok_injective within
  cases Result.ok_injective run
  exact ⟨⟨rfl,more c.reads k,fun _ h => h⟩,fun fit => by simpa [Fit] using fit⟩

/-- The direct namespaces of a body in a cover. A body outside of it keeps its own. -/
def Dir (cover : Cover) (s : scope.Scopes) (f : Facts) (b k : graph.Instance) : Prop :=
  (∃ alt, Cover.at cover s b = .ok (some alt) ∧ k ∈ alt.direct.ids.val) ∨
    ((∀ alt, Cover.at cover s b ≠ .ok (some alt)) ∧ Known f b k)

private theorem widened (plain : path ≠ .Ordinary) : ∀ it c r, ∀ xs, Rest it xs → Good r →
    Returns (fun p => Good p.1 ∧ (∀ b ∈ r.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
      (∀ b ∈ xs, b ∈ p.2.dependencies.val) ∧
      (Fit p.2 → ∀ b ∈ xs, ∀ k, Dir cover s f b k → k ∈ p.1.ids.val))
      (Cover.expand_loop it cover s f path c r) := by
  apply Cover.expand_loop.fixpoint_induct cover s f path
    (motive := fun loop => ∀ it c r, ∀ xs, Rest it xs → Good r →
      Returns (fun p => Good p.1 ∧ (∀ b ∈ r.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
        (∀ b ∈ xs, b ∈ p.2.dependencies.val) ∧
        (Fit p.2 → ∀ b ∈ xs, ∀ k, Dir cover s f b k → k ∈ p.1.ids.val)) (loop it c r))
  · frame_admissible
  intro loop ih it c r xs rest good p run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨b,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨good,fun _ h => h,.refl,nofun,fun _ => nofun⟩
  subst some_ eq
  obtain ⟨c1,wait,run⟩ := returned run
  obtain ⟨on1,dep⟩ := waiting wait
  have tail : ∀ {possible : agreement.Set} {m : Usize},
      (∀ k, Dir cover s f b k → k ∈ possible.ids.val) →
      (do
        let (yes,log2) ← solve.Changes.reserve c1 m
        if yes then
          do
          let (_,result1) ← agreement.Set.include r possible
          loop j log2 result1
        else loop j log2 r) = .ok p →
      Good p.1 ∧ (∀ b ∈ r.ids.val, b ∈ p.1.ids.val) ∧ Onward c p.2 ∧
        (∀ x ∈ b::ys, x ∈ p.2.dependencies.val) ∧
        (Fit p.2 → ∀ x ∈ b::ys, ∀ k, Dir cover s f x k → k ∈ p.1.ids.val) := by
    intro possible m holds run
    obtain ⟨⟨yes,c2⟩,take,run⟩ := returned run
    obtain ⟨on2,granted⟩ := reserving take
    cases yes with
    | true =>
      obtain ⟨⟨_,r1⟩,join,run⟩ := returned run
      obtain ⟨good1,mem,_⟩ := good.include join
      obtain ⟨last,keep,on3,deps,all⟩ := ih j c2 r1 ys later good1 p run
      refine ⟨last,fun x hit => keep x ((mem x).mpr (.inl hit)),(on1.trans on2).trans on3,?_,?_⟩
      · intro x hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact (on2.trans on3).deps _ dep
        · exact deps x hit
      · intro fit x hit k dir
        rcases List.mem_cons.mp hit with rfl | hit
        · exact keep k ((mem k).mpr (.inr (holds k dir)))
        · exact all fit x hit k dir
    | false =>
      obtain ⟨last,keep,on3,deps,_⟩ := ih j c2 r ys later good p run
      refine ⟨last,keep,(on1.trans on2).trans on3,?_,fun fit => ?_⟩
      · intro x hit
        rcases List.mem_cons.mp hit with rfl | hit
        · exact (on2.trans on3).deps _ dep
        · exact deps x hit
      · cases granted (on3.fit fit)
  obtain ⟨o,at_,run⟩ := returned run
  cases o with
  | none =>
    obtain ⟨a,sum,run⟩ := returned run
    obtain ⟨v,kind,run⟩ := returned run
    have kind : v = a.direct := by
      cases path <;> first
        | exact absurd rfl plain
        | exact (Result.ok_injective kind).symm
    subst kind
    obtain ⟨possible,base,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    refine tail ?_ run
    rintro k (⟨alt,other,_⟩ | ⟨_,a',read,eq⟩)
    · cases Result.ok_injective (other.symm.trans at_)
    · cases Option.some.inj (read.symm.trans (summary_iff.mp sum))
      exact ((good_base base).2 k).mpr eq
  | some alt =>
    obtain ⟨possible,kind,run⟩ := returned run
    have kind : possible = alt.direct := by
      cases path <;> first
        | exact absurd rfl plain
        | exact (Result.ok_injective kind).symm
    subst kind
    obtain ⟨_,_,run⟩ := returned run
    refine tail ?_ run
    rintro k (⟨alt',other,hit⟩ | ⟨none_,_⟩)
    · cases Result.ok_injective (other.symm.trans at_)
      exact hit
    · exact (none_ alt at_).elim

/-- A widened set holds the namespace of each of its bodies. -/
theorem expanded (plain : path ≠ .Ordinary) (run : Cover.expand cover s f r path c = .ok (q,d)) :
    Good q ∧ Onward c d ∧ (∀ b ∈ r.ids.val, b ∈ d.dependencies.val) ∧
      (Fit d → ∀ b ∈ r.ids.val, ∀ k, Dir cover s f b k → k ∈ q.ids.val) := by
  unfold Cover.expand at run
  obtain ⟨z,make,run⟩ := returned run
  obtain ⟨good,_⟩ := good_empty make
  obtain ⟨flag,kind,run⟩ := returned run
  have kind : flag = false := by
    cases path <;> first
      | exact absurd rfl plain
      | exact (Result.ok_injective kind).symm
  subst kind
  obtain ⟨⟨r1,z1⟩,same,run⟩ := returned run
  cases Result.ok_injective same
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  have rest : Rest (core.slice.iter.Iter.mk (alloc.vec.Vec.deref r.ids) 0) r.ids.val := by
    simpa using rest_start (alloc.vec.Vec.deref r.ids)
  obtain ⟨last,_,on,deps,all⟩ := widened plain _ c z _ rest good (q,d) run
  exact ⟨last,on,deps,all⟩

/-- Whether a path reads only public members. -/
def sight : agreement.Path → Bool
  | .Open => true
  | _ => false

private theorem member_read {b : graph.Instance} {w : graph.Name} {m : graph.Member}
    (good : Aligned s.properties) (hit : Entry s.properties b w m) :
    scope.Scopes.member s b w = .ok (some m) := by
  obtain ⟨o,get,exactly⟩ := Ownership.indexed good b w
  unfold scope.Scopes.member
  rw [get,bind_ok,(exactly m).mpr hit]

/-- The children of a set hold the body of each member that one of its bodies shows. -/
private theorem descended (aligned : Aligned s.properties) (table : Aligned f.offered)
    (plain : path ≠ .Ordinary) (w : graph.Name) : ∀ it x, ∀ xs, Rest it xs → Good x →
    Returns (fun r => Good r ∧ (∀ b ∈ x.ids.val, b ∈ r.ids.val) ∧
      ∀ b ∈ xs, ∀ m p, (world g s f).has (sight path) b w m → g.members.val[m.val]? = some p →
        p.body ∈ r.ids.val) (children_loop it g s f path w x false) := by
  apply children_loop.fixpoint_induct g s f path w false
    (motive := fun loop => ∀ it x, ∀ xs, Rest it xs → Good x →
      Returns (fun r => Good r ∧ (∀ b ∈ x.ids.val, b ∈ r.ids.val) ∧
        ∀ b ∈ xs, ∀ m p, (world g s f).has (sight path) b w m → g.members.val[m.val]? = some p →
          p.body ∈ r.ids.val) (loop it x))
  · frame_admissible
  intro loop ih it x xs rest good r run
  dsimp only at run
  obtain ⟨⟨o,j⟩,step,run⟩ := returned run
  rcases next_rest rest step with ⟨none_,eq⟩ | ⟨b,ys,some_,eq,later⟩
  · subst none_ eq
    cases Result.ok_injective run
    exact ⟨good,fun _ h => h,nofun⟩
  subst some_ eq
  obtain ⟨flag,kind,run⟩ := returned run
  obtain ⟨found,look,run⟩ := returned run
  have sees : ∀ m, (world g s f).has (sight path) b w m → found = some m := by
    intro m has
    cases path with
    | Ordinary => exact absurd rfl plain
    | Open =>
      cases Result.ok_injective kind
      simp only [↓reduceIte] at look
      rcases has with ⟨_,public_⟩ | ⟨no,_⟩
      · have shown := ((public_iff table).mp public_).run aligned table
        exact Result.ok_injective (look.symm.trans shown)
      · cases no
    | Direct =>
      cases Result.ok_injective kind
      simp only [Bool.false_eq_true,↓reduceIte] at look
      rcases has with ⟨no,_⟩ | ⟨_,entry⟩
      · cases no
      · exact Result.ok_injective (look.symm.trans (member_read aligned entry))
  cases found with
  | none =>
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨last,keep,all⟩ := ih j x ys later good r run
    refine ⟨last,keep,fun a hit m p has member => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · cases sees m has
    · exact all a hit m p has member
  | some m' =>
    obtain ⟨p',read,run⟩ := returned run
    obtain ⟨x1,add,run⟩ := returned run
    obtain ⟨good1,mem,_⟩ := good.add add
    obtain ⟨last,keep,all⟩ := ih j x1 ys later good1 r run
    refine ⟨last,fun a hit => keep a ((mem a).mpr (.inl hit)),fun a hit m p has member => ?_⟩
    rcases List.mem_cons.mp hit with rfl | hit
    · cases sees m has
      cases Option.some.inj (member.symm.trans ((Admit.property_iff g _ _).mp read))
      exact keep _ ((mem _).mpr (.inr rfl))
    · exact all a hit m p has member

private theorem descends {x : agreement.Set} {w : graph.Name} (aligned : Aligned s.properties)
    (table : Aligned f.offered) (plain : path ≠ .Ordinary)
    (run : agreement.children g s f x path w = .ok r) : Good r ∧
      ∀ b ∈ x.ids.val, ∀ m p, (world g s f).has (sight path) b w m →
        g.members.val[m.val]? = some p → p.body ∈ r.ids.val := by
  unfold agreement.children at run
  obtain ⟨z,make,run⟩ := returned run
  obtain ⟨good,_⟩ := good_empty make
  obtain ⟨flag,kind,run⟩ := returned run
  have kind : flag = false := by
    cases path <;> first
      | exact absurd rfl plain
      | exact (Result.ok_injective kind).symm
  subst kind
  simp only [Bool.false_eq_true,↓reduceIte,bind_ok,uncurry_apply_pair] at run
  obtain ⟨it,start,run⟩ := returned run
  cases Result.ok_injective start
  have rest : Rest (core.slice.iter.Iter.mk (alloc.vec.Vec.deref x.ids) 0) x.ids.val := by
    simpa using rest_start (alloc.vec.Vec.deref x.ids)
  have good : Good {z with failure := false} := good.like rfl rfl
  obtain ⟨last,_,all⟩ := descended aligned table plain w _ _ _ rest good r run
  exact ⟨last,all⟩

variable {W : World} {pub : Bool}

/-- The members that follow the head of a path, the first one in front. -/
private inductive Along (g : graph.Graph) (W : World) (pub : Bool)
    (D : graph.Instance → graph.Instance → Prop) :
    List graph.Name → graph.Instance → graph.Instance → Prop
  | done {x : graph.Instance} : Along g W pub D [] x x
  | pass {w ws m p} {x y z : graph.Instance} (next : D x y) (has : W.has pub y w m)
      (member : g.members.val[m.val]? = some p) (rest : Along g W pub D ws p.body z) :
      Along g W pub D (w::ws) x z

private theorem plainer (g : graph.Graph) (W : World) (pub : Bool) (i : graph.Instance) :
    ∀ n, Returns (fun m => (∀ {D b}, Paths g W true pub D i n b → Paths g W true pub D i m b) ∧
      ∀ e, g.nodes.val[m.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r)
      («structure».plain_loop g n) := by
  apply «structure».plain_loop.fixpoint_induct g (motive := fun loop => ∀ n,
    Returns (fun m => (∀ {D b}, Paths g W true pub D i n b → Paths g W true pub D i m b) ∧
      ∀ e, g.nodes.val[m.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r) (loop n))
  · frame_admissible
  intro loop ih n m run
  dsimp only at run
  obtain ⟨e,node,run⟩ := returned run
  have read := (Admit.expr_iff g n e).mp node
  cases term : e.term <;> simp only [term] at run <;>
    try
      cases Result.ok_injective run
      refine ⟨fun h => h,fun e' again => ?_⟩
      cases Option.some.inj (again.symm.trans read)
      simp [term]
  rename_i o l r
  obtain ⟨keep,last⟩ := ih o m run
  refine ⟨fun path => keep ?_,last⟩
  cases path with
  | grace _ at_ same rest =>
    cases Option.some.inj (at_.symm.trans read)
    injection same.symm.trans term with one two three
    exact one ▸ rest
  | head at_ same | block at_ same | step at_ same =>
    cases Option.some.inj (at_.symm.trans read)
    cases same.symm.trans term

/-- The walk to the head leaves the members on the stack. -/
private theorem climbs (g : graph.Graph) (W : World) (pub : Bool) (i : graph.Instance) :
    ∀ n (st : walk.Pending graph.Name), ∀ ws, Stack st ws →
      (∀ e, g.nodes.val[n.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r) →
      Returns (fun p => ∃ vs, Stack p.2 vs ∧
        (∀ {D b a}, Paths g W true pub D i n b → Along g W pub D ws b a →
          ∃ b', Paths g W true pub D i p.1 b' ∧ Along g W pub D vs b' a) ∧
        ∀ e, g.nodes.val[p.1.val]? = some e → (∀ o l r, e.term ≠ .Grace o l r) ∧
          ∀ r w k x, e.term ≠ .Dot r w k none x) (Cover.reach_loop0 g n st) := by
  apply Cover.reach_loop0.fixpoint_induct g
    (motive := fun loop => ∀ n (st : walk.Pending graph.Name), ∀ ws, Stack st ws →
      (∀ e, g.nodes.val[n.val]? = some e → ∀ o l r, e.term ≠ .Grace o l r) →
      Returns (fun p => ∃ vs, Stack p.2 vs ∧
        (∀ {D b a}, Paths g W true pub D i n b → Along g W pub D ws b a →
          ∃ b', Paths g W true pub D i p.1 b' ∧ Along g W pub D vs b' a) ∧
        ∀ e, g.nodes.val[p.1.val]? = some e → (∀ o l r, e.term ≠ .Grace o l r) ∧
          ∀ r w k x, e.term ≠ .Dot r w k none x) (loop n st))
  · frame_admissible
  intro loop ih n st ws stack clear p run
  dsimp only at run
  obtain ⟨e,node,run⟩ := returned run
  have read := (Admit.expr_iff g n e).mp node
  have here := clear e read
  cases term : e.term <;> simp only [term] at run <;>
    try
      cases Result.ok_injective run
      refine ⟨ws,stack,fun path along => ⟨_,path,along⟩,fun e' again => ?_⟩
      cases Option.some.inj (again.symm.trans read)
      exact ⟨here,by simp [term]⟩
  rename_i r w k o x
  cases o with
  | some _ =>
    cases Result.ok_injective run
    refine ⟨ws,stack,fun path along => ⟨_,path,along⟩,fun e' again => ?_⟩
    cases Option.some.inj (again.symm.trans read)
    exact ⟨here,by simp [term]⟩
  | none =>
    obtain ⟨st1,push,run⟩ := returned run
    obtain ⟨n1,strip,run⟩ := returned run
    obtain ⟨keep,clean⟩ := plainer g W pub i r n1 strip
    obtain ⟨vs,last,along,final⟩ := ih n1 st1 (w::ws) (stack_pushed stack push) clean p run
    refine ⟨vs,last,fun path rest => ?_,final⟩
    cases path with
    | grace _ at_ same _ =>
      cases Option.some.inj (at_.symm.trans read)
      exact (here _ _ _ same).elim
    | head at_ same | block at_ same =>
      cases Option.some.inj (at_.symm.trans read)
      cases same.symm.trans term
    | step at_ same before next has member =>
      cases Option.some.inj (at_.symm.trans read)
      injection same.symm.trans term with one two
      subst one two
      exact along (keep before) (.pass next has member rest)

/-- The head of a path of the cover. -/
private theorem heads (plain : path ≠ .Ordinary)
    (ends : ∀ e, g.nodes.val[n.val]? = some e → (∀ o l r, e.term ≠ .Grace o l r) ∧
      ∀ r w k x, e.term ≠ .Dot r w k none x)
    (run : Cover.head cover g s f (i,n) path c = .ok (r,d)) : d = c ∧ Good r ∧
      ∀ D b, Paths g (world g s f) true (sight path) D i n b → b ∈ r.ids.val := by
  unfold Cover.head at run
  obtain ⟨z,make,run⟩ := returned run
  obtain ⟨good,_⟩ := good_empty make
  obtain ⟨e,node,run⟩ := returned run
  have read := (Admit.expr_iff g n e).mp node
  obtain ⟨one,two⟩ := ends e read
  have inside : ∀ {D b}, Paths g (world g s f) true (sight path) D i n b →
      (∃ w m p, e.term = .Read w ∧ (world g s f).see i w m ∧ g.members.val[m.val]? = some p ∧
        b = p.body) ∨ e.term = .Block b := by
    intro D b path
    cases path with
    | grace _ at_ same _ =>
      cases Option.some.inj (at_.symm.trans read)
      exact (one _ _ _ same).elim
    | head at_ same see member =>
      cases Option.some.inj (at_.symm.trans read)
      exact .inl ⟨_,_,_,same,see,member,rfl⟩
    | block at_ same =>
      cases Option.some.inj (at_.symm.trans read)
      exact .inr same
    | step at_ same =>
      cases Option.some.inj (at_.symm.trans read)
      exact (two _ _ _ _ same).elim
  cases term : e.term <;> simp only [term] at run
  case Block b =>
    obtain ⟨r1,add,run⟩ := returned run
    cases Result.ok_injective run
    obtain ⟨last,mem,_⟩ := good.add add
    refine ⟨rfl,last,fun D a path => ?_⟩
    rcases inside path with ⟨_,_,_,other,_⟩ | same
    · cases term.symm.trans other
    · cases term.symm.trans same
      exact (mem b).mpr (.inr rfl)
  case Read w =>
    obtain ⟨flag,kind,run⟩ := returned run
    have kind : flag = false := by
      cases path <;> first
        | exact absurd rfl plain
        | exact (Result.ok_injective kind).symm
    subst kind
    simp only [Bool.false_eq_true,↓reduceIte] at run
    obtain ⟨r1,bind_,run⟩ := returned run
    cases Result.ok_injective run
    unfold agreement.binding at bind_
    obtain ⟨z1,make1,bind_⟩ := returned bind_
    obtain ⟨good1,_⟩ := good_empty make1
    obtain ⟨chain,way,bind_⟩ := returned bind_
    have way : chain = .OpenHead := by
      cases path <;> first
        | exact absurd rfl plain
        | exact (Result.ok_injective way).symm
    subst way
    obtain ⟨o,look,bind_⟩ := returned bind_
    have found := found_iff.mp look
    have sees : ∀ m, (world g s f).see i w m → ∃ a, o = some (.Property a m) := by
      rintro m ⟨_,a,other⟩
      exact ⟨a,Result.ok_injective (look.symm.trans (found_iff.mpr other))⟩
    have none_ : (∀ a m, o ≠ some (.Property a m)) →
        ∀ D b, Paths g (world g s f) true (sight path) D i n b → False := by
      intro no D b path
      rcases inside path with ⟨w',m,_,same,see,_⟩ | other
      · cases term.symm.trans same
        obtain ⟨a,eq⟩ := sees m see
        exact no a m eq
      · cases term.symm.trans other
    cases o with
    | none =>
      cases Result.ok_injective bind_
      exact ⟨rfl,good1,fun D b path => (none_ (by simp) D b path).elim⟩
    | some a =>
      cases a with
      | Parameter a p =>
        cases Result.ok_injective bind_
        exact ⟨rfl,good1.like rfl rfl,fun D b path => (none_ (by simp) D b path).elim⟩
      | Property a m =>
        obtain ⟨p,prop,bind_⟩ := returned bind_
        obtain ⟨last,mem,_⟩ := good1.add bind_
        refine ⟨rfl,last,fun D b path => ?_⟩
        rcases inside path with ⟨w',m',p',same,see,member,rfl⟩ | other
        · cases term.symm.trans same
          obtain ⟨_,eq⟩ := sees m' see
          cases eq
          cases Option.some.inj (member.symm.trans ((Admit.property_iff g _ _).mp prop))
          exact (mem _).mpr (.inr rfl)
        · cases term.symm.trans other
  all_goals
    cases Result.ok_injective run
    first
      | (refine ⟨rfl,good,fun D b path => ?_⟩
         rcases inside path with ⟨_,_,_,other,_⟩ | other <;> cases term.symm.trans other)
      | (refine ⟨rfl,good.like rfl rfl,fun D b path => ?_⟩
         rcases inside path with ⟨_,_,_,other,_⟩ | other <;> cases term.symm.trans other)

private theorem crosses (aligned : Aligned s.properties) (table : Aligned f.offered)
    (plain : path ≠ .Ordinary) : ∀ (st : walk.Pending graph.Name) c r, ∀ ws, Stack st ws →
    Good r → Returns (fun p => Good p.1 ∧ Onward c p.2 ∧ (Fit p.2 →
      ∀ D : graph.Instance → graph.Instance → Prop,
        (∀ x ∈ p.2.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
        ∀ b ∈ r.ids.val, ∀ a, Along g (world g s f) (sight path) D ws b a → a ∈ p.1.ids.val))
      (Cover.reach_loop1 st cover g s f path c r) := by
  apply Cover.reach_loop1.fixpoint_induct cover g s f path
    (motive := fun loop => ∀ (st : walk.Pending graph.Name) c r, ∀ ws, Stack st ws →
      Good r → Returns (fun p => Good p.1 ∧ Onward c p.2 ∧ (Fit p.2 →
        ∀ D : graph.Instance → graph.Instance → Prop,
          (∀ x ∈ p.2.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
          ∀ b ∈ r.ids.val, ∀ a, Along g (world g s f) (sight path) D ws b a → a ∈ p.1.ids.val))
        (loop st c r))
  · frame_admissible
  intro loop ih st c r ws stack good p run
  dsimp only at run
  obtain ⟨⟨o,st1⟩,pop,run⟩ := returned run
  rcases stack_popped stack pop with ⟨none_,eq,_⟩ | ⟨w,vs,some_,eq,tail⟩
  · subst none_ eq
    cases Result.ok_injective run
    refine ⟨good,.refl,fun _ D _ b hit a along => ?_⟩
    cases along
    exact hit
  subst some_ eq
  obtain ⟨⟨q,c1⟩,widen,run⟩ := returned run
  obtain ⟨r1,child,run⟩ := returned run
  obtain ⟨_,on1,deps,wide⟩ := expanded plain widen
  obtain ⟨good1,down⟩ := descends aligned table plain child
  obtain ⟨last,on2,all⟩ := ih st1 c1 r1 vs tail good1 p run
  refine ⟨last,on1.trans on2,fun fit D sub b hit a along => ?_⟩
  cases along with
  | pass next has member rest =>
    have inside := wide (on2.fit fit) b hit _ (sub b (on2.deps b (deps b hit)) _ next)
    exact all fit D sub _ (down _ inside _ _ has member) a rest

/-- A path of the cover finds each body that the path finds under namespaces of the cover. -/
theorem reached (aligned : Aligned s.properties) (table : Aligned f.offered)
    (plain : path ≠ .Ordinary) (run : Cover.reach cover g s f (i,n) path c = .ok (r,d)) :
    Good r ∧ Onward c d ∧ (Fit d → ∀ D : graph.Instance → graph.Instance → Prop,
      (∀ x ∈ d.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
      ∀ b, Paths g (world g s f) true (sight path) D i n b → b ∈ r.ids.val) := by
  unfold Cover.reach at run
  obtain ⟨n1,strip,run⟩ := returned run
  obtain ⟨keep,clear⟩ := plainer g (world g s f) (sight path) i n n1 strip
  obtain ⟨st,fresh,run⟩ := returned run
  obtain ⟨_,again,empty⟩ := RustM4.Stack.fresh graph.Name
  cases Result.ok_injective (fresh.symm.trans again)
  obtain ⟨⟨n2,st2⟩,climb,run⟩ := returned run
  obtain ⟨vs,stack,along,ends⟩ := climbs g (world g s f) (sight path) i n1 _ [] empty clear _ climb
  obtain ⟨⟨r1,c1⟩,head,run⟩ := returned run
  obtain ⟨same,good,top⟩ := heads plain ends head
  obtain ⟨last,on,all⟩ := crosses aligned table plain st2 c1 r1 vs stack good (r,d) run
  rw [same] at on
  refine ⟨last,on,fun fit D sub b path => ?_⟩
  obtain ⟨b',first,rest⟩ := along (keep path) .done
  exact all fit D sub b' (top D b' first) b rest

/-- A path of the cover together with the namespace at its end. -/
theorem spread (aligned : Aligned s.properties) (table : Aligned f.offered)
    (plain : path ≠ .Ordinary) (run : Cover.reach cover g s f (i,n) path c = .ok (r,d))
    (more : Cover.expand cover s f r path d = .ok (q,e)) :
    Good q ∧ Onward c e ∧ (Fit e → ∀ D : graph.Instance → graph.Instance → Prop,
      (∀ x ∈ e.dependencies.val, ∀ k, D x k → Dir cover s f x k) →
      ∀ k, Reach g (world g s f) true (sight path) D i n k → k ∈ q.ids.val) := by
  obtain ⟨_,on1,all⟩ := reached aligned table plain run
  obtain ⟨last,on2,deps,wide⟩ := expanded plain more
  refine ⟨last,on1.trans on2,fun fit D sub k ⟨b,path,next⟩ => ?_⟩
  have hit := all (on2.fit fit) D (fun x mem => sub x (on2.deps x mem)) b path
  exact wide fit b hit k (sub b (deps b hit) k next)

end RustM4.Configured.SourceAnswering
