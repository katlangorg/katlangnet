import Proofs.M4.SourceReplayingComplete
import Proofs.M4.SourceScheduledRewritingTables

/-! A list that another body reads has one copy for each spelling of its name.
The same spelling finds the same copy again, also in a longer program. -/

namespace RustM4.Configured.SourceReplaying

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement SourceChoosing
open SourceScheduledRewriting (Titled entry_mem)

variable {g h a b : graph.Graph} {M N H n c d : Nat} {ns : List Nat} {S : catalog.Key → Prop} {l : graph.Patterns}
  {s : scope.Scopes} {f : «structure».Facts} {t : overlay.Map} {R : graph.Node → Prop} {x y : signature.lists.Lists}
  {v w : alloc.vec.Vec graph.Pattern} {r : signature.Read}

/-! ## More lists do not change a spelling -/

theorem expr_same (adds : Adds g h) (n : graph.Node) : graph.Graph.expr h n = graph.Graph.expr g n := by
  rw [adds.program]
  rfl

private theorem plain_same (adds : Adds g h) : ∀ d (n : graph.Node), d ≤ 1024 → Tall g d n →
    «structure».plain_loop h n = «structure».plain_loop g n := by
  intro d
  induction d with
  | zero => intro n _ t; cases t
  | succ d ih =>
    intro n le t
    rw [«structure».plain_loop.eq_def h,«structure».plain_loop.eq_def g,expr_same adds]
    cases t with
    | @intro _ _ e read grace _ _ _ _ =>
      rw [(Admit.expr_iff ..).mpr read]
      simp only [bind_ok]
      cases eq : e.term
      case Grace m a b => exact ih m (by omega) (grace m a b eq)
      all_goals rfl

private theorem ended (g : graph.Graph) (key : catalog.Key) : overlay.Map.view_key_loop none g key = .ok key := by
  rw [overlay.Map.view_key_loop.eq_def]

private theorem letters_same (adds : Adds g h) : ∀ d (t : graph.Term) (key : catalog.Key), d ≤ 1024 →
    (∀ m k x o c, t = .Dot m k x o c → Tall g d m) →
    overlay.Map.view_key_loop (some t) h key = overlay.Map.view_key_loop (some t) g key := by
  intro d
  induction d with
  | zero =>
    intro t key _ dot
    rw [overlay.Map.view_key_loop.eq_def (some t) h,overlay.Map.view_key_loop.eq_def (some t) g]
    cases t <;> simp only [ended]
    case Dot m k x o c => cases dot m k x o c rfl
  | succ d ih =>
    intro t key le dot
    rw [overlay.Map.view_key_loop.eq_def (some t) h,overlay.Map.view_key_loop.eq_def (some t) g]
    cases t <;> simp only [ended]
    case Dot m k x o c =>
      cases o with
      | some _ => rfl
      | none =>
        have here := dot m k x none c rfl
        dsimp only
        refine congrArg _ (funext fun v => congrArg _ (funext fun w => ?_))
        rw [show «structure».plain h m = «structure».plain g m from plain_same adds (d+1) m le here]
        obtain ⟨a,run,tall⟩ := finishes (plain_tall le here)
        rw [run]
        simp only [bind_ok]
        rw [expr_same adds]
        cases tall with
        | @intro _ _ e read _ dot' _ _ _ =>
          rw [(Admit.expr_iff ..).mpr read]
          simp only [bind_ok]
          exact ih e.term _ (by omega) dot'

/-- The expression that names a callee, and the receivers below it. -/
theorem naming_runs (a : Titled t g) (n : graph.Node) :
    overlay.Map.naming t g n ⦃ o => ∀ e, o = some e → ∀ m k x o c, e = .Dot m k x o c → Tall g 1023 m ⦄ := by
  unfold overlay.Map.naming
  obtain ⟨o,run,known⟩ := finishes (index_runs a.aligned n 0#usize)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl (by simp)
  | some i =>
    dsimp only
    obtain ⟨z,run,tall⟩ := finishes (plain_runs (a.written i (entry_mem (known i rfl))))
    rw [run,bind_ok]
    cases tall with
    | @intro _ _ e read _ dot _ _ _ =>
      rw [(Admit.expr_iff ..).mpr read]
      simp only [bind_ok]
      exact returns rfl fun e' eq => by cases eq; exact dot

theorem naming_same (a : Titled t g) (adds : Adds g h) (n : graph.Node) :
    overlay.Map.naming t h n = overlay.Map.naming t g n := by
  unfold overlay.Map.naming
  obtain ⟨o,run,known⟩ := finishes (index_runs a.aligned n 0#usize)
  rw [run]
  simp only [bind_ok]
  cases o with
  | none => rfl
  | some i =>
    dsimp only
    rw [show «structure».plain h i = «structure».plain g i from
      plain_same adds 1024 i le_rfl (a.written i (entry_mem (known i rfl)))]
    simp only [expr_same adds]

theorem key_same (a : Titled t g) (adds : Adds g h) (n : graph.Node) (key : catalog.Key) :
    overlay.Map.view_key t h n key = overlay.Map.view_key t g n key := by
  unfold overlay.Map.view_key
  rw [naming_same a adds]
  obtain ⟨o,run,below⟩ := finishes (naming_runs a n)
  rw [run]
  simp only [bind_ok]
  cases o with
  | none => simp only [ended]
  | some e => rw [letters_same adds 1023 e key (by omega) (below e rfl)]

theorem titled_more (a : Titled t g) (adds : Adds g h) : Titled t h := by
  refine ⟨a.aligned,fun n hit => ?_⟩
  have keep : ∀ d (n : graph.Node), Tall g d n → Tall h d n := by
    intro d n tall
    rw [adds.program]
    induction tall with
    | intro read _ _ member names block one two => exact .intro read one two member names block
  exact keep _ n (a.written n hit)

/-! ## One copy for each spelling -/

/-- The table key of a list that the read `r` names. -/
def spelling (t : overlay.Map) (g : graph.Graph) (r : signature.Read) (l : graph.Patterns) : Result catalog.Key := do
  let key ← scope.pair l 0#usize
  overlay.Map.view_key t g r.reference key

theorem spelling_same (a : Titled t g) (adds : Adds g h) : spelling t h r l = spelling t g r l := by
  unfold spelling
  simp only [key_same a adds]

theorem spelling_runs (a : Titled t g) (r : signature.Read) (l : graph.Patterns) :
    spelling t g r l ⦃ _k => True ⦄ := by
  have far := RustM3.spaceForSource
  unfold spelling scope.pair catalog.Key.new
  simp only [bind_ok]
  obtain ⟨v,push,one⟩ := RustM2.push (alloc.vec.Vec.new Usize) l (by simp; omega)
  obtain ⟨w,push',two⟩ := RustM2.push v 0#usize (by simp [one]; omega)
  rw [push,bind_ok,push',bind_ok]
  simp only [bind_ok]
  exact WP.spec_mono (a.view_key r.reference ⟨w,alloc.vec.Vec.new _⟩ (by simp [two,one]; omega)) fun _ _ => trivial

/-- The tables know the copy that the read `r` of the list `l` names. -/
def Viewed (t : overlay.Map) (g : graph.Graph) (S : catalog.Key → Prop) (r : signature.Read) (l : graph.Patterns) : Prop :=
  ∃ k, spelling t g r l = .ok k ∧ S k

theorem Viewed.later (e : Viewed t g S r l) (a : Titled t g) (adds : Adds g h) {U : catalog.Key → Prop}
    (sub : ∀ k, S k → U k) : Viewed t h U r l :=
  e.imp fun k p => ⟨(spelling_same a adds).trans p.1,sub k p.2⟩

theorem Listing.know (e : Listing g N H S x n) {U : catalog.Key → Prop} (all : ∀ k, U k → Has x.views k) :
    Listing g N H U x n := ⟨e.forms,e.contents,e.merged,e.parts,⟨e.views.1,all⟩,e.facts⟩

private theorem vote_loop_runs : ∀ (k : Nat) (i : Usize) (b : graph.Graph), v.val.length - i.val = k →
    Eased a l.val v b → signature.shapes.vote_loop b l i ⦃ c => Eased a l.val v c ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i b size e
  obtain ⟨w,read,twins⟩ := e.twins
  have same := twins.length_eq
  have most := w.property
  rw [signature.shapes.vote_loop.eq_def]
  step with items_low (List.getElem?_eq_some_iff.mp read).1 as ⟨s,x,found,content⟩
  cases Option.some.inj (read.symm.trans found)
  step with fetched as ⟨r,at'⟩
  rw [content] at at'
  cases r with
  | none => exact returns rfl e
  | some p =>
    have ahead : i.val < w.val.length := (List.getElem?_eq_some_iff.mp at'.symm).1
    have succ : (core.num.Usize.saturating_add i 1#usize).val = i.val + 1 := RustM3.Layout.inc_val i (by omega)
    dsimp only
    refine via (fun z => Eased a l.val v z) ?_ ?_
    · cases kind : p.kind
      case Bind y => exact replace_runs e read at'.symm kind rfl
      all_goals exact returns rfl e
    · intro z ok
      simp only [lift,bind_ok]
      exact ih (v.val.length - (i.val + 1)) (by omega) _ z (by rw [succ]) ok

private theorem twins_self (ps : List graph.Pattern) : List.Forall₂ Twin ps ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (.refl p) ih

theorem vote_runs (read : a.patterns.val[l.val]? = some v) :
    signature.shapes.vote a l ⦃ b => Eased a l.val v b ⦄ :=
  vote_loop_runs _ 0#usize a rfl ⟨rfl,rfl,.refl a _,⟨v,read,twins_self _⟩⟩

/-- What a look at callees leaves. At most `c` lists are there afterwards. -/
structure Looked (g : graph.Graph) (M N H : Nat) (ns : List Nat) (S : catalog.Key → Prop) (c n : Nat)
    (y : signature.lists.Lists) (h : graph.Graph) : Prop where
  adds : Adds g h
  home : Worded h M N ns
  tables : Listing h N H S y n
  lists : h.patterns.val.length ≤ c

private theorem fresh_runs (b : Bool) (owner : r.identity.val < g.bodies.val.length) :
    (if b then do
      let a ← graph.Graph.body g r.identity
      match a.kind with
      | graph.Definition.Inferred => ok false
      | graph.Definition.Written => ok false
      | graph.Definition.Branch => ok false
      | graph.Definition.Family => ok true
      | graph.Definition.Alias _ _ _ => ok false
      | graph.Definition.Native _ => ok false
    else ok false) ⦃ _f => True ⦄ := by
  cases b
  · simp only [Bool.false_eq_true,ite_false]
    exact returns rfl trivial
  · simp only [ite_true]
    have read := List.getElem?_eq_getElem owner
    rw [(Admit.body_iff ..).mpr read,bind_ok]
    cases g.bodies.val[r.identity.val].kind <;> exact returns rfl trivial

private theorem qualified_runs (a : Titled t g) (n : graph.Node) :
    overlay.Map.qualified t g n ⦃ _b => True ⦄ := by
  unfold overlay.Map.qualified
  obtain ⟨o,run,_⟩ := finishes (naming_runs a n)
  rw [run,bind_ok]
  cases o with
  | none => exact returns rfl trivial
  | some e => cases e <;> exact returns rfl trivial

/-- One look at a list. The tables know it afterwards. -/
theorem view_runs (titled : Titled t g) (home : Worded g M N ns) (e : Listing g N H S x n)
    (owner : r.identity.val < g.bodies.val.length) (low : l.val < g.patterns.val.length)
    (room : n < Usize.max) (lists : g.patterns.val.length < Usize.max) :
    signature.lists.Lists.view x g t r l ⦃ p y h => Looked g M N H ns S (g.patterns.val.length + 1) (n+1) y h ∧
      p.val < h.patterns.val.length ∧ Viewed t h (Has y.views) r l ∧ ∀ k, Has x.views k → Has y.views k ⦄ := by
  have all := spelling_runs titled r l
  obtain ⟨key,spelled',_⟩ := finishes all
  unfold signature.lists.Lists.view
  have run := spelled'
  unfold spelling at run
  obtain ⟨key0,first,second⟩ := returned run
  rw [first,bind_ok,second,bind_ok]
  step with e.views.1.found key as ⟨o,known,absent⟩
  cases o with
  | some p =>
    have mem : Has x.views key := by
      by_contra no
      cases absent.mpr no
    exact returns rfl ⟨⟨.refl g,home,e.mono le_rfl (Nat.le_succ n),by omega⟩,known p rfl,⟨key,spelled',mem⟩,fun _ h => h⟩
  | none =>
    dsimp only
    refine WP.spec_bind (qualified_runs titled r.reference) ?_
    intro b _
    refine WP.spec_bind (fresh_runs b owner) ?_
    intro fresh _
    obtain ⟨v,read⟩ : ∃ v, g.patterns.val[l.val]? = some v := ⟨_,List.getElem?_eq_getElem low⟩
    step with copy_runs read as ⟨z,eq⟩
    step with signature_runs g z (by omega) as ⟨copy,a,laid⟩
    obtain ⟨w,stored,twins⟩ := laid.added
    rw [eq] at twins
    have place := laid.place
    have at' : a.patterns.val[copy.val]? = some w := by rw [stored,place]; simp
    refine WP.spec_bind (show _ ⦃ b => ∃ r, b = {g with patterns := b.patterns} ∧
        b.patterns.val = g.patterns.val ++ [r] ∧ List.Forall₂ Twin v.val r.val ⦄ by
      cases fresh
      · simp only [Bool.false_eq_true,ite_false]
        exact returns rfl ⟨w,laid.program,stored,twins⟩
      · simp only [ite_true]
        step with vote_runs at' as ⟨d,eased⟩
        obtain ⟨r,last,twins'⟩ := eased_last eased stored place
        exact ⟨r,by rw [eased.program,laid.program],last,twins_trans twins twins'⟩) ?_
    rintro b' ⟨u,program,last,same⟩
    obtain ⟨xs,walk,small⟩ := home.shelf.finite v (List.mem_of_getElem? read)
    obtain ⟨ys,walk',size⟩ := copied_walk walk same
    have adds : Adds g b' := ⟨program,by rw [last]; exact List.prefix_append ..⟩
    obtain ⟨_,home'⟩ := home.more program last (adds.expansion walk') (by omega)
      ((home.names v (List.mem_of_getElem? read)).twin same)
    have here : copy.val < b'.patterns.val.length := by rw [last,place]; simp
    have tables := e.adds home.shelf adds
    step with tables.views.1.noted key (x := copy) here room as ⟨y,views,mem,old⟩
    have more := tables.mono (m := n+1) le_rfl (Nat.le_succ n)
    exact ⟨⟨adds,home',⟨more.forms,more.contents,more.merged,more.parts,⟨views,fun k s => old k (e.views.2 k s)⟩,more.facts⟩,
      by rw [last]; simp⟩,here,⟨key,(spelling_same titled adds).trans spelled',mem⟩,old⟩

/-- A second look at a list that the tables know changes nothing. -/
theorem view_again (e : Listing g N H S x n) (known : Viewed t g (Has x.views) r l) :
    signature.lists.Lists.view x g t r l ⦃ p y h => p.val < g.patterns.val.length ∧ y = x ∧ h = g ⦄ := by
  obtain ⟨key,run,mem⟩ := known
  unfold signature.lists.Lists.view
  unfold spelling at run
  obtain ⟨key0,first,second⟩ := returned run
  rw [first,bind_ok,second,bind_ok]
  step with e.views.1.found key as ⟨o,good,absent⟩
  cases o with
  | some p => exact returns rfl ⟨good p rfl,rfl,rfl⟩
  | none => exact absurd mem (absent.mp rfl)

end RustM4.Configured.SourceReplaying
