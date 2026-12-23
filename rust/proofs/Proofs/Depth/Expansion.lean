import Proofs.Depth.Measures

/-! Use the first written binding as the missing-output location, falling back to the clause name. -/

namespace RustM3.Depth

open Aeneas.Std katlang_kernel RustM2 parser parser.measure Grammar Storage

section

variable {t : raw.Tree} {m : Parser} {p : Path}

open parser.declarations parser.declarations.groups

def Anchors (m : Parser) : Prop :=
  ∀ (id : raw.Group) (g : raw.Clauses) (h : Syntax.Head) (s : Syntax.Scope) arms,
    m.tree.groups.val[id.val]? = some g → g.grouping = .Ordinary →
    Reads m.tree (.branches g.branches.val) (.branches (.mk h s :: arms)) →
    ∃ f k, m.declarations.families.val[id.val]? = some f ∧ f.facts.val[0]? = some k ∧
      k.first_binding = ((flattened h.parameters).filterMap patternName).head?

theorem firstBinding {id : raw.Group} {g : raw.Clauses} {h : Syntax.Head} {s : Syntax.Scope} {arms}
    (stored : m.tree.groups.val[id.val]? = some g) (ordinary : g.grouping = .Ordinary)
    (bs : Reads m.tree (.branches g.branches.val) (.branches (.mk h s :: arms))) (map : Anchors m) :
    Declarations.anchor m.declarations id h.nameSpan =
      .ok (((flattened h.parameters).filterMap patternName).headD h.nameSpan) := by
  obtain ⟨f,k,pos,fact,loc⟩ := map _ _ _ _ _ stored ordinary bs
  simp only [Declarations.anchor,Declarations.family,Family.impl.facts,readAt,deref_val,pos,show (0#usize).val = 0 from rfl,fact,
    bind_ok,loc]
  cases (flattened h.parameters).filterMap patternName <;> rfl

def Scheduled (t : raw.Tree) (p : Path) (op : Operation) (loc : Option source.Span)
    (xs : List Spine) : Prop :=
  ∀ (w : Work) (js : Jobs), Slots w.tasks w.pending js → js.length + xs.length ≤ Usize.max →
    w.missing.val.length < Usize.max →
    ∃ (q : Work) (ps : List Part), op w = .ok q ∧
      Slots q.tasks q.pending ((ps.map (p,·)) ++ js) ∧ List.Forall₂ (Represents t) ps xs ∧
      q.height = w.height ∧ q.missing.val = w.missing.val ++ loc.toList

theorem Builds.direct {op xs} (r : Builds t p op xs) : Scheduled t p op none xs := by
  intro w js pos room _
  obtain ⟨q,ps,run,remaining,rep,h,miss⟩ := r w js pos room
  exact ⟨q,ps,run,remaining,rep,h,by simp [miss]⟩

end

/-! Each path obeys the documented weights. A node without a span inherits the nearest enclosing source location. -/

section

variable {t : raw.Tree} {p : Path}

def Increase (p : Path) (v : Result Path) (n : Nat) (loc : Option source.Span) : Prop :=
  ∃ q, v = .ok q ∧ q.depth.val = p.depth.val + n ∧ q.nearest = loc.or p.nearest

theorem charge (p : Path) (i : Usize) (small : p.depth.val ≤ 640) (ok : i.val ≤ 7) :
    Increase p (Path.plus p i) i.val none := by
  have huge := RustM2.room
  exact ⟨{p with depth := core.num.Usize.saturating_add p.depth i},by simp [Path.plus,lift],add_val p.depth i (by omega),rfl⟩

theorem move (p : Path) (loc : Option source.Span) (i : Usize)
    (small : p.depth.val ≤ 640) (ok : i.val ≤ 7) :
    Increase p (Aeneas.Std.bind (if core.option.Option.is_some loc = true
      then .ok {p with nearest := loc} else .ok p) (fun q => Path.plus q i)) i.val loc := by
  cases loc with
  | none => simpa [core.option.Option.is_some] using charge p i small ok
  | some s =>
    simpa [core.option.Option.is_some,Increase] using charge {p with nearest := some s} i small ok

theorem weight {n f site} (h : Reads t (.node n) (.term (.mk f site))) (small : p.depth.val ≤ 640) :
    Increase p (descend t p (.Expression n)) (termWeight f) site.extent := by
  cases h with
  | @node _ e _ get form =>
    cases e with
    | mk x loc src depth =>
      simp only [descend,Arena.expr get,bind_ok,location]
      cases form with
      | dot _ opt _ =>
        cases opt
        · simp only [bind_ok,Bool.false_eq_true,ite_false]; exact move p loc 1#usize small (by decide)
        simp only [bind_ok,ite_true]; exact move p loc 2#usize small (by decide)
      | call | capture => simp only [bind_ok,ite_true]; exact move p loc 2#usize small (by decide)
      | _ => simp only [bind_ok,Bool.false_eq_true,ite_false]; exact move p loc 1#usize small (by decide)

theorem conditional {id ps} (r : Reads t (.level id) (.patterns ps)) (small : p.depth.val ≤ 640) :
    Increase p (descend t p (.ConditionalHead id)) (patternWeight ps) none := by
  obtain ⟨i,get,len⟩ := count r
  simp only [descend,get,bind_ok]
  by_cases one : i = 1#usize
  · have size : ps.length = 1 := by rw [←len,one];rfl
    obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp size
    obtain ⟨q,read,rel⟩ := atPattern r (j := 0#usize) (x := a) rfl
    simp only [one,ite_true,read,bind_ok]
    cases rel with
    | seq_pattern | list_pattern => simp only [bind_ok,ite_true]; exact charge p 1#usize small (by decide)
    | _ => exact ⟨p,by simp,rfl,rfl⟩
  rw [ite_eq_right one]
  have c := charge p 1#usize small (by decide)
  have size : ps.length ≠ 1 := by simpa [eqval,len] using one
  match ps with
  | [] => exact c
  | [_] => simp at size
  | _::_::_ => exact c

end

/-! A single ordinary clause folds its body directly into the algorithm path. Missing outputs are queued until the traversal succeeds. -/

section

open parser.declarations parser.declarations.groups

variable {m : Parser} {p : Path}

theorem size {b es} (r : Reads m.tree (.bundle b) (.rows es)) :
    ∃ i, raw.Tree.size m.tree b = .ok i ∧ i.val = es.length := by
  cases r with
  | @bundle _ v _ get elems =>
    have data : Fragment.Fields m.tree b v.val := ⟨v,get,rfl⟩
    obtain ⟨i,n,len⟩ := data.size
    exact ⟨i,n,len.trans (nodePairs elems).length_eq⟩

theorem ordinary {id : raw.Group} {g : raw.Clauses} {h : Syntax.Head} {s : Syntax.Scope} {arms}
    (stored : m.tree.groups.val[id.val]? = some g) (ord : g.grouping = .Ordinary)
    (bs : Reads m.tree (.branches g.branches.val) (.branches (.mk h s :: arms))) (map : Anchors m) :
    Scheduled m.tree p (fun w => Work.group w m p id) (Grammar.anchor h s)
      (contents s ++ [parameters h.parameters]) := by
  have firstLoc := firstBinding stored ord bs map
  obtain ⟨c,get,view⟩ := onBranch stored bs (i := 0#usize) (a := .mk h s) rfl
  have fetchClauses : Tree.clauses m.tree id = .ok g := by simp [Tree.clauses,readAt,stored]
  cases view with
  | @clause _ ps _ pats sub =>
    have work := (pushed (.level pats) p).compose (body sub)
    obtain ⟨i,arity,len⟩ := count pats
    cases sub with
    | @body _ _ _ _ es pos _ _ out =>
      obtain ⟨j,sizeJ,outputLen⟩ := size (m := m) out
      simp only [Work.group,fetchClauses,ord,bind_ok,get,arity,Arena.scope pos,sizeJ]
      by_cases nonempty : 0#usize < i
      · have someP : ps.isEmpty = false := by
          simp [UScalar.lt_equiv,len] at nonempty
          simp [List.isEmpty_eq_false_iff,←List.length_pos_iff,nonempty]
        by_cases noRows : j = 0#usize
        · have empty : es.isEmpty = true := by simp [←List.length_eq_zero_iff,←outputLen,noRows]
          simp only [Storage.armHead] at firstLoc
          simp only [nonempty,noRows,ite_true,firstLoc,bind_ok,anchor,Storage.armHead,output,someP,empty,
            Bool.not_false,Bool.true_and]
          intro w js pos room slot
          let ref := ((flattened ps).filterMap patternName).headD c.name
          let v := {w with missing := Arena.snoc w.missing ref slot}
          obtain ⟨q,qs,run,pending,rep,high,miss⟩ := work v js pos room
          refine ⟨q,qs,?_,pending,rep,high,?_⟩
          · simp only [Arena.append w.missing (((flattened ps).filterMap patternName).headD c.name) slot,bind_ok]
            exact run
          simp [miss,v,Arena.list,ref]
        have ne : j.val ≠ 0 := by simpa [eqval] using noRows
        simp only [nonempty,ite_true,ite_eq_right noRows,bind_ok]
        have full : es.isEmpty = false := by cases es <;> first | rfl | simp_all
        simp only [anchor,Storage.armHead,output,full,Bool.and_false,Bool.false_eq_true,ite_false]
        exact work.direct
      have empty : ps = [] := by simpa [UScalar.lt_equiv,len] using nonempty
      simp only [ite_eq_right nonempty,bind_ok]
      simp only [anchor,Storage.armHead,empty,List.isEmpty_nil,Bool.not_true,Bool.false_and,
        Bool.false_eq_true,ite_false] at *
      exact work.direct

end

/-! One path step on any represented part. Empty parameter levels have weight zero. -/

section

variable {m : Parser} {r : Path}

def Step (m : Parser) (r : Path) (part : Part) (s : Spine) : Prop :=
  match s with
  | .join cost loc missing children =>
    Increase r (descend m.tree r part) cost loc ∧
    ∀ p : Path, Scheduled m.tree p (fun w => Work.children w m p part) missing children

theorem step {a : Part} {s : Spine} (h : Represents m.tree a s) (map : Anchors m)
    (small : r.depth.val ≤ 640) : Step m r a s := by
  cases h with
  | @expr n e sub =>
    cases e with
    | mk f loc =>
      rw [walk]
      exact ⟨weight sub small,fun p => (expression (p := p) sub).direct⟩
  | body sub =>
    exact ⟨charge r 1#usize small (by decide),fun p => (body (p := p) sub).direct⟩
  | @group id g a more sub =>
    cases sub with
    | @group _ clauses _ _ get members =>
      cases a with
      | mk h s =>
        simp only [family,groupTree]
        cases eq : clauses.grouping with
        | Ordinary =>
          exact ⟨charge r 1#usize small (by decide),fun p => ordinary (p := p) get eq members map⟩
        | Conditional =>
          refine ⟨charge r 1#usize small (by decide),?_⟩
          intro p
          simp [Work.children,Work.group,parser.declarations.groups.Tree.clauses,readAt,get,eq]
          exact (branches (p := p) get members).direct
  | @level id ps sub =>
    rw [parameters]
    refine ⟨?_,fun p => (patterns (p := p) sub).direct⟩
    obtain ⟨i,get,len⟩ := count sub
    simp only [descend,get,bind_ok]
    by_cases zero : i = 0#usize
    · have nil : ps = [] := by simpa [eqval,len] using zero
      rw [ite_eq_left zero,nil]
      exact ⟨r,rfl,rfl,rfl⟩
    have nonempty : ps.isEmpty = false := by cases ps <;> first | rfl | simp [eqval,len] at zero
    rw [ite_eq_right zero,nonempty]
    exact charge r 1#usize small (by decide)
  | head sub => exact ⟨conditional sub small,fun p => (pushed (.level sub) p).direct⟩
  | unused => exact ⟨charge r 7#usize small (by decide),fun p => (nil m.tree p).direct⟩

end

end RustM3.Depth
