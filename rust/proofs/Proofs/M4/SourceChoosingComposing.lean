import Proofs.M4.SourceChoosingMerges
import Proofs.M4.HeadInspect

/-! A complete composition. The output is inspected, and a recovery changes
only modes and markers of its captures. Every stored list is finite at the
end, so the next composition can start from the new program. -/

namespace RustM4.Configured.SourceChoosing

open Aeneas Aeneas.Std Result katlang_kernel RustM2 Ownership SourceScheduledSettlement

variable {g a b c : graph.Graph} {ns : List Nat} {o : Nat → Prop} {ps xs : List graph.Pattern} {M N n : Nat}
  {l new : graph.Patterns} {v w : alloc.vec.Vec graph.Pattern} {p : graph.Pattern}

/-- A walk is also a forest of levels. -/
theorem unfolded (e : Patterns.Expansion g ps xs) :
    ∀ o, ∃ ys, HeadRules.Unfold g o ps ys ∧ ys.map (·.pattern) = xs := by
  induction e with
  | empty => exact fun _ => ⟨[],.nil,rfl⟩
  | node here _ _ below rest =>
    intro o
    obtain ⟨ys,one,eq⟩ := below false
    obtain ⟨zs,two,same⟩ := rest o
    exact ⟨_,.cons here one two,by simp [eq,same]⟩

theorem violation_runs (shelf : Shelf g M N) (read : g.patterns.val[l.val]? = some v)
    (room : 2 * g.patterns.val.length < Usize.max) : signature.shapes.violation g l ⦃ _r => True ⦄ := by
  obtain ⟨ns,_,_,names⟩ := shelf.names
  obtain ⟨xs,walk,_⟩ := shelf.finite v (List.mem_of_getElem? read)
  have all := walked names walk (names v (List.mem_of_getElem? read))
  obtain ⟨ys,tree,eq⟩ := unfolded walk true
  have large := RustM3.spaceForSource
  obtain ⟨r,run,_⟩ := HeadRules.inspect (w := Usize.max - 1) ⟨by omega,room⟩ read tree (by
    intro x mem
    obtain ⟨y,hit,cap⟩ := List.mem_filterMap.mp mem
    have inside : y.pattern ∈ xs := eq ▸ List.mem_map_of_mem hit
    have word : spelled y.pattern = some x.name := by
      unfold HeadRules.capture at cap
      unfold spelled
      split at cap
      · rename_i kind; cases cap; rw [kind]
      · cases cap
    have := ((all _ inside).1 _ word).2
    omega)
  unfold signature.shapes.violation
  rw [run,bind_ok]
  exact returns rfl trivial

/-- One stored list keeps its groups, words and places. No other list changes. -/
structure Eased (a : graph.Graph) (at' : Nat) (v : alloc.vec.Vec graph.Pattern) (b : graph.Graph) : Prop where
  program : b = {a with patterns := b.patterns}
  count : b.patterns.val.length = a.patterns.val.length
  kept : Keeps a b (· = at')
  twins : ∃ w, b.patterns.val[at']? = some w ∧ List.Forall₂ Twin v.val w.val

private theorem twins_refl (ps : List graph.Pattern) : List.Forall₂ Twin ps ps := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih => exact .cons (.refl p) ih

theorem Twin.trans {p q r : graph.Pattern} (a : Twin p q) (b : Twin q r) : Twin p r :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩

private theorem twins_set {ps qs : List graph.Pattern} (t : List.Forall₂ Twin ps qs) :
    ∀ {i : Nat} {q r}, qs[i]? = some q → Twin q r → List.Forall₂ Twin ps (qs.set i r) := by
  induction t with
  | nil => intro i q r read _; simp at read
  | cons same rest ih =>
    intro i q r read twin
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at read; cases read; exact .cons (same.trans twin) rest
    | succ i => exact .cons same (ih (by simpa using read) twin)

/-- One capture of an open list is replaced by another of the same name. -/
theorem replace_runs (e : Eased a l.val v b) (read : b.patterns.val[l.val]? = some w) {i : Usize}
    (here : w.val[i.val]? = some p) {x y : graph.Capture} (kind : p.kind = .Bind x) (named : y.name = x.name) :
    signature.shapes.replace b l i y ⦃ c => Eased a l.val v c ⦄ := by
  have low := (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨u,hit,twins⟩ := e.twins
  cases Option.some.inj (read.symm.trans hit)
  unfold signature.shapes.replace
  simp only [lift,alloc.vec.Vec.deref_mut,bind_ok,uncurry_apply_pair,held,read,here]
  have shape : (⟨b.patterns.slice.set_opt l (some ⟨w.slice.set_opt i (some {p with kind := .Bind y})⟩)⟩ :
      alloc.vec.Vec _) = RustM3.write b.patterns l (RustM3.write w i {p with kind := .Bind y}) := rfl
  refine returns rfl ⟨?_,?_,?_,⟨RustM3.write w i {p with kind := .Bind y},?_,?_⟩⟩
  · rw [e.program]
  · simp only [shape,RustM3.write_val,List.length_set]; exact e.count
  · intro j x out old
    simp only [shape,RustM3.write_val]
    rw [List.getElem?_set_ne (by omega)]
    exact e.kept j x out old
  · simp only [shape,RustM3.write_val]
    exact List.getElem?_set_self low
  · rw [RustM3.write_val]
    exact twins_set twins here ⟨by simp [Patterns.child,kind],by simp [spelled,kind,named],rfl⟩

private theorem recover_loop_runs : ∀ (k : Nat) (i : Usize) (seen : Bool) (b : graph.Graph),
    v.val.length - i.val = k → Eased a l.val v b →
      signature.shapes.recover_loop b l seen i ⦃ c => Eased a l.val v c ⦄ := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro i seen b size e
  obtain ⟨w,read,twins⟩ := e.twins
  have same := twins.length_eq
  have most := w.property
  rw [signature.shapes.recover_loop.eq_def]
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
    refine via (fun z => Eased a l.val v z.1) ?_ ?_
    · cases kind : p.kind
      case Bind y =>
        dsimp only
        step with collecting_runs as ⟨f⟩
        split
        · refine via (fun z => Eased a l.val v z) ?_ (fun z ok => returns rfl ok)
          split
          · step with plain_runs as ⟨q,named⟩
            exact replace_runs e read at'.symm kind named
          · exact returns rfl e
        · exact returns rfl e
      all_goals exact returns rfl e
    · rintro ⟨z,seen'⟩ ok
      simp only [uncurry_apply_pair,lift,bind_ok]
      exact ih (v.val.length - (i.val + 1)) (by omega) _ seen' z (by rw [succ]) ok

theorem recover_runs (read : a.patterns.val[l.val]? = some v) :
    signature.shapes.recover a l ⦃ b => Eased a l.val v b ⦄ :=
  recover_loop_runs _ 0#usize false a rfl ⟨rfl,rfl,.refl a _,⟨v,read,twins_refl _⟩⟩

theorem Closed.eased (h : Closed a ns (· = l.val) M) (read : a.patterns.val[l.val]? = some v)
    (e : Eased a l.val v b) : Closed b ns (· = l.val) M := by
  intro i u hit
  by_cases top : i = l.val
  · subst top
    obtain ⟨w,again,twins⟩ := e.twins
    cases Option.some.inj (again.symm.trans hit)
    obtain ⟨names,n,small,sure⟩ := h l.val v read
    exact ⟨names.twin twins,n,small,(sure.step e.kept).twin twins⟩
  · have old : a.patterns.val[i]? = some u := by
      have low := (List.getElem?_eq_some_iff.mp hit).1
      rw [e.count] at low
      obtain ⟨x,at'⟩ : ∃ x, a.patterns.val[i]? = some x := ⟨_,List.getElem?_eq_getElem low⟩
      rw [at',← hit,e.kept i x top at']
    obtain ⟨names,n,small,sure⟩ := h i u old
    exact ⟨names,n,small,sure.step e.kept⟩

/-- A copy of a stored list is closed as well. -/
theorem Closed.laid (h : Closed a ns o M) {i : Nat} (read : a.patterns.val[i]? = some w) (same : v.val = w.val)
    (laid : Laid a v new b) : Closed b ns o M := by
  obtain ⟨z,stored,twins⟩ := laid.added
  have keep : Keeps a b o := by
    intro j x _ at'
    rw [stored,List.getElem?_append_left (List.getElem?_eq_some_iff.mp at').1,at']
  intro j u hit
  by_cases old : j < a.patterns.val.length
  · rw [stored,List.getElem?_append_left old] at hit
    obtain ⟨names,n,small,sure⟩ := h j u hit
    exact ⟨names,n,small,sure.step keep⟩
  · have low := (List.getElem?_eq_some_iff.mp hit).1
    rw [stored,List.length_append,List.length_singleton] at low
    have top : j = a.patterns.val.length := by omega
    subst top
    rw [stored] at hit
    simp only [List.getElem?_concat_length,Option.some.injEq] at hit
    subst hit
    obtain ⟨names,n,small,sure⟩ := h i w read
    rw [same] at twins
    exact ⟨names.twin twins,n,small,(sure.step keep).twin twins⟩

theorem Keeps.front (h : Keeps g b fun _ => False) : g.patterns.val <+: b.patterns.val := by
  rw [List.prefix_iff_getElem?]
  exact fun i low => h i _ (by simp) (List.getElem?_eq_getElem low)

theorem answer_runs (low : l.val < a.patterns.val.length) :
    signature.shapes.answer a l ⦃ x => Shelved a x ⦄ := by
  unfold signature.shapes.answer
  step with requires_low low as ⟨b⟩
  exact ⟨low,low⟩

/-- A composition returns on stored answers, and its own answer is stored. -/
theorem composing : Composing := by
  intro g s f t R y M N P e xs world fit shelf space few mem low
  obtain ⟨ns,count,words,names⟩ := shelf.names
  have own := (fit.owners e mem).2
  obtain ⟨v,read⟩ : ∃ v, g.patterns.val[e.own.val]? = some v := ⟨_,List.getElem?_eq_getElem own⟩
  obtain ⟨ys,walk,_⟩ := shelf.finite v (List.mem_of_getElem? read)
  have room := space.own e mem v ys read walk
  have wide := space.walk
  have lists := space.lists
  unfold signature.shapes.compose
  step with emptiness as ⟨empty⟩
  split
  · step with answer_runs own as ⟨a,stored⟩
    show Adds g g ∧ Shelf g M N ∧ Shelved g a ∧ _
    exact ⟨.refl g,shelf,stored,by omega⟩
  step with begun_runs shelf names (by omega) read walk (by omega) as ⟨c,b,out,ws,w,state,place,stored,listed,sure⟩
  have left := state.names.room
  have long := sure.long
  have grown : b.patterns.val.length = g.patterns.val.length + 1 := by rw [stored]; simp
  have readW : b.patterns.val[out.val]? = some w := by rw [stored,place]; simp
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine WP.spec_bind (merges_runs world shelf names (by omega) (fun i eq => by
    cases eq; exact (fit.owners e mem).1) (by omega) xs.val _ c b ws _ w (rest_start xs) low state readW
    (by rw [List.length_range]; omega) (by rw [List.length_range]; omega) (by rw [List.length_range]; omega)) ?_
  rintro ⟨d,c'⟩ ⟨ws',rs',zs,last,F⟩
  simp only [uncurry_apply_pair]
  have closed := finished shelf names last place stored F sure listed (by rw [List.length_range]; omega)
  have total := F.lists
  have more := F.count
  rw [List.length_range] at total
  have same : d.names = g.names := by rw [last.program]
  obtain ⟨u,readU,_⟩ := F.filled w readW
  have high : out.val < d.patterns.val.length := (List.getElem?_eq_some_iff.mp readU).1
  have adds : Adds g d := ⟨last.program,last.old.front⟩
  have here : Shelf d M N := closed.shelf count (by rw [same]; exact words)
  rw [last.output]
  step with items_low high as ⟨s1,x1,_,_⟩
  step with items_low (show e.own.val < d.patterns.val.length by omega) as ⟨s2,x2,_,_⟩
  split
  · step with answer_runs (show e.own.val < d.patterns.val.length by omega) as ⟨a,done⟩
    exact ⟨adds,here,done,by omega⟩
  step with violation_runs here readU (by omega) as ⟨issue⟩
  refine via (fun z => Adds g z.1 ∧ Shelf z.1 M N ∧ out.val < z.1.patterns.val.length ∧
    z.2.val < z.1.patterns.val.length ∧ z.1.patterns.val.length ≤ 2 * g.patterns.val.length + 2) ?_ ?_
  · cases issue
    case some =>
      simp only [Option.isSome_some,ite_true]
      step with copy_runs readU as ⟨before,copied⟩
      step with signature_runs d before (by omega) as ⟨id,h,laid⟩
      obtain ⟨z,extra,_⟩ := laid.added
      have size : h.patterns.val.length = d.patterns.val.length + 1 := by rw [extra]; simp
      have readH : h.patterns.val[out.val]? = some u := by rw [extra,List.getElem?_append_left high,readU]
      step with recover_runs readH as ⟨k,eased⟩
      have keep : Keeps g k fun _ => False := by
        intro i x _ at'
        have lowI := (List.getElem?_eq_some_iff.mp at').1
        refine eased.kept i x (by omega) ?_
        have old := last.old i x (by simp) at'
        rw [extra,List.getElem?_append_left (List.getElem?_eq_some_iff.mp old).1,old]
      have program : k = {g with patterns := k.patterns} := by rw [eased.program,laid.program,last.program]
      have names' : k.names = g.names := by rw [program]
      refine ⟨⟨program,keep.front⟩,((closed.laid readU copied laid).eased readH eased).shelf count
        (by rw [names']; exact words),?_,?_,?_⟩
      · rw [eased.count]; omega
      · rw [eased.count,laid.place]; omega
      · rw [eased.count]; omega
    case none =>
      simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
      exact returns rfl ⟨adds,here,high,high,by show d.patterns.val.length ≤ _; omega⟩
  · rintro ⟨z,joined⟩ ⟨adds,here,one,two,size⟩
    simp only [uncurry_apply_pair]
    step with requires_low one as ⟨r⟩
    exact ⟨adds,here,⟨two,one⟩,size⟩

end RustM4.Configured.SourceChoosing
