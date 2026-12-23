import Proofs.Driver.PatternValues
import Proofs.Driver.Repairs
import Proofs.Driver.Actions

/-! A binder rewrite touches only its assigned cell and leaves all other levels intact. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage

section

open diagnostics lexer reader Grammar parser signatures

variable {t u : raw.Tree} {a : Point} {v : Reader}

variable {j : Nat}

open Arena

variable {id : raw.Patterns} {v' : raw.Tree} {vs : Vec raw.Pattern} {x' : raw.Pattern}
  {n : Usize} {rs ss : List raw.Pattern}

/-- Only the designated cell may change during one level pass.
Earlier and later levels, including unvisited children, are retained. -/
structure Patch (t : raw.Tree) (id : raw.Patterns) (u : raw.Tree) : Prop where
  form : u = {t with patterns := u.patterns}
  height : u.patterns.val.length = t.patterns.val.length
  away : ∀ ⦃j : raw.Patterns⦄ ⦃xs⦄, t.patterns.val[j.val]? = some xs →
    j ≠ id → u.patterns.val[j.val]? = some xs

theorem Patch.refl (t : raw.Tree) (id : raw.Patterns) : Patch t id t :=
  ⟨rfl,rfl,fun _ _ get _ => get⟩

theorem Patch.thenPatch (a : Patch t id u) (b : Patch u id v') : Patch t id v' := by
  refine ⟨?_,b.height.trans a.height,fun _ _ get ne => b.away (a.away get ne) ne⟩
  conv => lhs;rw [b.form,a.form]

theorem Patch.write (t : raw.Tree) (id : raw.Patterns) (vs : Vec raw.Pattern) :
    Patch t id (setLevel t id vs) := by
  refine ⟨rfl,setLevel_size _ _ _,?_⟩
  intro j v get ne
  exact (Arena.untouched t.patterns id vs j.val (fun e => ne (UScalar.eq_of_val_eq e))).trans get

theorem retyped (site : t.patterns.val[id.val]? = some vs)
    (list : vs.val = rs ++ x'::ss) (pos : n.val = rs.length)
    (b : raw.Binding) :
    ∃ u v, raw.Tree.rebind t id n b = .ok u ∧ Patch t id u ∧
      u.patterns.val[id.val]? = some v ∧ v.val = rs ++ .Bind b::ss := by
  let ys := write vs n (.Bind b)
  have read : vs.val[n.val]? = some x' := by simp [list,pos]
  refine ⟨_,ys,Fragment.rebind site read b,Patch.write t id ys,changedLevel site,?_⟩
  rw [show ys = write vs n (.Bind b) by rfl,write_val,list,pos,List.set_append_right _ _ le_rfl]
  simp

end

/-! The level loop repairs each excess collecting binding before recording its shape. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {t u : raw.Tree} {v : Reader}

variable {x : Pat} {i : Nat}

variable {id : raw.Patterns} {vs : Vec raw.Pattern} {head : Head} {x' : raw.Pattern}
  {n count : Usize} {rs ss : List raw.Pattern}

def flagged (h : Head) (seen : Bool) (x : Pat) :=
  {h with excess := h.excess || (seen && matchesCollect x)}

def checking (w : SourceFile) (t : raw.Tree) (id : raw.Patterns) (count n : Usize)
    (h : Head) (seen : Bool) :=
  Head.level_loop h w.text w.initial.numbers.deref t id count n seen

theorem repairStep (w : SourceFile) (head : Head) (seen : Bool)
    (site : t.patterns.val[id.val]? = some vs)
    (list : vs.val = rs ++ x'::ss) (pos : n.val = rs.length)
    (lt : n.val < count.val) (type' : Label i x' x) :
    ∃ u v y, Patch t id u ∧ u.patterns.val[id.val]? = some v ∧ v.val = rs ++ y::ss ∧
      Label i y (repairedItem false seen x) ∧
      checking w t id count n head seen =
        Aeneas.Std.bind (Head.item (flagged head seen x) w.text w.initial.numbers.deref y
          (decide (id = head.root))) (fun next =>
            checking w u id count (Layout.inc n) next (seen || matchesCollect x)) := by
  have read : vs.val[n.val]? = some x' := by simp [list,pos]
  have lt' : n < count := lt
  unfold checking
  rw [Head.level_loop,ite_eq_left lt',Fragment.selected site read]
  cases type' with
  | @bind b =>
    obtain ⟨loc,form⟩ := b
    cases form with
    | Collect mark =>
      cases seen with
      | true =>
        obtain ⟨u,v,replace,patch,at',eq⟩ := retyped site list pos ⟨loc,.Fixed⟩
        have current : v.val[n.val]? = some (.Bind ⟨loc,.Fixed⟩) := by simp [eq,pos]
        refine ⟨u,v,_,patch,at',eq,.bind (b := ⟨loc,.Fixed⟩),?_⟩
        simp [replace,Fragment.selected at' current,flagged,matchesCollect,Storage.binding,Layout.inc,lift]
      | false =>
        refine ⟨t,vs,_,.refl _ _,site,list,.bind (b := ⟨loc,.Collect mark⟩),?_⟩
        simp [Fragment.selected site read,flagged,matchesCollect,Storage.binding,Layout.inc,lift]
    | Fixed | Meta =>
      refine ⟨t,vs,_,.refl _ _,site,list,?_,?_⟩
      · exact .bind (b := _)
      simp [Fragment.selected site read,flagged,matchesCollect,Storage.binding,Layout.inc,lift]
  | seq e =>
    refine ⟨t,vs,_,.refl _ _,site,list,.seq e,?_⟩
    simp [Fragment.selected site read,flagged,matchesCollect,Layout.inc,lift]
  | list e =>
    refine ⟨t,vs,_,.refl _ _,site,list,.list e,?_⟩
    simp [Fragment.selected site read,flagged,matchesCollect,Layout.inc,lift]
  | _ =>
    refine ⟨t,vs,_,.refl _ _,site,list,?_,?_⟩
    · constructor
    simp [Fragment.selected site read,flagged,matchesCollect,Layout.inc,lift]

end

/-! Iterator correctness and termination for all cells in a parameter level. -/

section

open diagnostics lexer reader Grammar parser signatures

variable {w : SourceFile} {t u : raw.Tree} {v z : Reader}

variable {ps qs : List Pat} {x : Pat} {i : Nat}

variable {ns : List Word} {h : Head} {future : List Pat} {start direct nested outer seen : Bool}
  {idx count id : Usize} {rest prev : List raw.Pattern} {vs : Vec raw.Pattern} {reserve : Nat}

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 4096 in
theorem checkCells (cells : Cells i rest qs)
    (site : t.patterns.val[id.val]? = some vs) (list : vs.val = prev ++ rest)
    (pos : idx.val = prev.length) (total : count.val = vs.val.length)
    (before : h.root.val ≤ i) (flag : outer = decide (id = h.root))
    (ok : Examined w.s start direct nested ps h)
    (usable : ∀ x ∈ repair false seen qs, guardAt w 0 w.text.val.length x)
    (complete : ns = classOf w.s (ps ++ (repair false seen qs ++ future)))
    (space : FitsHead h ps (outlay (repair false seen qs) + reserve)) :
    ∃ h' u v rs, checking w t id count idx h seen = .ok (h',u) ∧ Patch t id u ∧
      u.patterns.val[id.val]? = some v ∧ v.val = prev ++ rs ∧
      Cells i rs (repair false seen qs) ∧
      Received w.s ns start direct nested outer ps h (i-h.root.val) (repair false seen qs) h' ∧
      h'.excess = (h.excess || excessAfter seen qs) ∧
      FitsHead h' (ps ++ repair false seen qs) reserve := by
  induction cells generalizing h t vs prev idx seen ps direct nested with
  | nil =>
    have done : ¬idx < count := by simp [UScalar.lt_equiv,total,list,pos]
    refine ⟨h,t,vs,[],?_,.refl _ _,site,list,.nil,receivedNone ok,?_,?_⟩
    · rw [checking,Head.level_loop,ite_eq_right done]
    · cases seen <;> simp [excessAfter]
    simpa [repair,outlay] using space
  | @cons i x xs item items label children ih =>
    let next := seen || matchesCollect item
    let value := repairedItem false seen item
    let ys := repair false next items
    let z := flagged h seen item
    have same : repair false seen (item::items) = value::ys := rfl
    rw [same] at usable complete space ⊢
    rw [levelBudget_cons,Nat.add_assoc] at space
    have lt : idx.val < count.val := by simp [total,list,pos]
    obtain ⟨u,v,b,patch,place,newList,correct,step⟩ := repairStep w h seen site list pos lt label
    have correct' : Label i b value := correct
    have face : Examined w.s start direct nested ps z := ok.change _ h.shape
    have fit : FitsHead z ps (2+stringWidth value+(outlay ys+reserve)) := space.change _
    have mark := fit.names
    have lim := fit.symbols
    have coeff := fit.coeffs
    obtain ⟨h',call,part⟩ := examine face correct' (usable value (by simp))
      (qs := ys++future) complete (by omega) (by omega) (by omega) outer
    have sameRoot : h'.root = h.root := part.root
    have size : (sublevels value).length = (sublevels item).length := by simp [value,childRepair]
    have room := vs.property
    have at' : (Layout.inc idx).val = (prev++[b]).length := by
      rw [Layout.inc_val idx (by omega),pos];simp
    obtain ⟨out,final,d,rs,run,changes,held,all,later,received,bad,paid⟩ :=
      ih place (prev := prev++[b]) (by simpa using newList) at'
        (by simp [total,list,newList]) (by rw [sameRoot];omega) (by rw [sameRoot,←flag])
        (seen := next) part.fact (fun y mem => usable y (List.mem_cons_of_mem _ mem))
        (by simpa using complete) (part.next fit)
    have applied : checking w t id count idx h seen =
        checking w u id count (Layout.inc idx) h' next := by
      rw [step,←flag,call,bind_ok]
    refine ⟨out,final,d,b::rs,applied.trans run,patch.thenPatch changes,held,
      by simpa using all,.cons correct' (by rwa [size]),?_,?_,?_⟩
    · have eq : i+(sublevels item).length-h'.root.val =
          i-h.root.val+(sublevels value).length := by rw [size,sameRoot];omega
      rw [eq] at received
      exact receivedMore (h := h) value z.excess part received
    · rw [bad,part.excess,excessiveStep]
      simp only [z,flagged,next,Bool.or_assoc]
    simpa using paid

end

/-! Expected delimiters, pattern starters and synchronizing tokens. -/

section

open diagnostics lexer reader Grammar Machine patterns

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

theorem At.expect (h : At w r t p v) (space : Space w p) (k : Kind)
    (limit : k ≠ .EndOfFile) :
    ∃ z a, Reader.expect v k = .ok z ∧ Read w (Grammar.expect w.s k) p a () ∧
      At w r t a z ∧ Ends p a ∧
      ((w.s.word p.index).kind = k → p.index < a.index ∧ p.errors = a.errors) := by
  let op := w.s.word p.index
  unfold Grammar.expect
  by_cases eq : op.kind = k
  · have more : op.kind ≠ .EndOfFile := by rwa [eq]
    refine ⟨_,_,?_,?_,h.advance more,Ends.read _ _,?_⟩
    · simp [Reader.expect,h.current,Layout.sameKind,h.toCursor.advance,op] at eq ⊢
      simp [eq]
    · apply Read.seq (look _ _)
      change (w.s.word p.index).kind = k at eq
      rw [ite_eq_left eq]
      exact .view (.pass (.value _ _))
    exact fun _ => ⟨by change p.index < (advancePoint w p).index;rw [consumedIndex more];omega,rfl⟩
  let why := Problem.Expected k op.kind
  obtain ⟨n,get,after⟩ := h.issue space why op.span
  refine ⟨_,_,?_,?_,after,⟨le_rfl,le_rfl,by simp [said],by simp [said],rfl,rfl,rfl,rfl⟩,
    fun yes => False.elim (eq yes)⟩
  · change (w.s.word p.index).kind ≠ k at eq
    simp [Reader.expect,h.current,Layout.sameKind,eq,Reader.here]
    exact get
  apply Read.seq (look _ _)
  rw [ite_eq_right eq]
  exact error _ _ _ _

theorem patBegins (k : Kind) : patterns.starts k = .ok (beginsPattern k) := by
  cases k <;> rfl

theorem patStop (x : lexer.Token) :
    patterns.boundary x = .ok (Grammar.boundary x.kind) := by
  simp only [patterns.boundary,Layout.sameKind,close_eq,bind_ok]
  cases x.kind <;> simp [Grammar.boundary,terminal]

theorem beginningLive {k : Kind} (h : beginsPattern k = true) :
    Grammar.boundary k = false := by cases k <;> first | rfl | contradiction

end

end RustM3.Driver
