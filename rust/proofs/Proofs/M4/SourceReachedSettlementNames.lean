import Proofs.M4.SourceReachedSettlementParts
import Proofs.M4.MeterDocument

/-! A marked name is stored right after its reference. Each mark is one
token that the reader has passed, and the reader passes no token twice.
So the marks of all marked names together stay below the token index. -/

namespace RustM4.Configured.SourceReachedSettlement.Marks

open Aeneas.Std katlang_kernel RustM3 parser Access.Root ParserRoom
open Journal (OnTape Tracked Stamp stamp)

/-- One entry for each marked name, with the number of its marks. -/
def Paid (ns : List raw.Expr) (n : Nat) : Prop :=
  ∃ known : List (Nat × Nat), (known.map Prod.fst).Nodup ∧
    (∀ e ∈ ns, ∀ x g, e.form = .Grace x g → (x.val,g.prefix.val + g.suffix.val) ∈ known) ∧
    (∀ y ∈ known, ∃ e s, ns[y.1]? = some e ∧ e.form = .Resolve s) ∧
    (known.map Prod.snd).sum ≤ n

variable {p q : Parser} {w : Driver.SourceFile} {r v : reader.Reader} {a b : List raw.Expr}
  {n m : Nat} {α β : Type}

theorem Paid.grow (h : Paid a n) (step : Ext a b) (le : n ≤ m) : Paid b m := by
  obtain ⟨known,single,all,named,sum⟩ := h
  refine ⟨known,single,fun e mem x g form => ?_,fun y mem => ?_,sum.trans le⟩
  · obtain ⟨d,old,same⟩ := step.same e mem x g form
    exact all d old x g same
  obtain ⟨e,s,read,form⟩ := named y mem
  exact ⟨e,s,step.kept _ _ read,form⟩

/-- The step pays for new marks with tokens. -/
def Step (w : Driver.SourceFile) (a : List raw.Expr) (s : Stamp) (b : List raw.Expr)
    (t : Stamp) : Prop :=
  OnTape w s → Paid a s.index → OnTape w t ∧ Paid b t.index

abbrev Goes (w : Driver.SourceFile) (a : List raw.Expr) (s : Stamp) {α : Type} [Read α]
    [Journal.Read α] (m : Result α) :=
  Returns (fun u => Step w a s (Read.get u) (Journal.Read.get u)) m

theorem Goes.call [Read α] [Journal.Read α] {s : Stamp} {m : Result α} (tree : Keeps a m)
    (read : Journal.Keeps s m) : Goes w a s m := by
  intro u run on paid
  have moved := read u run
  exact ⟨moved.bound on,paid.grow (tree u run) moved.index⟩

theorem Goes.bind [Read α] [Journal.Read α] [Read β] [Journal.Read β] {s : Stamp}
    {m : Result α} {k : α → Result β} (first : Goes w a s m)
    (rest : ∀ u, Goes w (Read.get u) (Journal.Read.get u) (k u)) :
    Goes w a s (Aeneas.Std.bind m k) := by
  intro z get on paid
  obtain ⟨u,call,step⟩ := returned get
  obtain ⟨next,more⟩ := first u call on paid
  exact rest u z step next more

theorem Goes.reader [Journal.Read α] [Read β] [Journal.Read β] {s : Stamp}
    {m : Result α} {k : α → Result β} (first : Journal.Keeps s m)
    (rest : ∀ u, Goes w a (Journal.Read.get u) (k u)) :
    Goes w a s (Aeneas.Std.bind m k) := by
  intro z get on paid
  obtain ⟨u,call,step⟩ := returned get
  have moved := first u call
  exact rest u z step (moved.bound on) (paid.grow (Ext.refl _) moved.index)

theorem Goes.skip [Read β] [Journal.Read β] {s : Stamp} {m : Result α} {k : α → Result β}
    (rest : ∀ u, Goes w a s (k u)) : Goes w a s (Aeneas.Std.bind m k) := by
  intro z get
  obtain ⟨u,_,step⟩ := returned get
  exact rest u z step

theorem Goes.text [Read β] [Journal.Read β] {s : Stamp} {t : lexer.Token}
    {k : raw.Form → Result β} (rest : ∀ f, Plain f → Goes w a s (k f)) :
    Goes w a s (Aeneas.Std.bind (grammar.text_form t) k) := by
  intro z get
  obtain ⟨f,call,step⟩ := returned get
  refine rest f ?_ z step
  rw [grammar.text_form] at call
  split at call
  · simp at call
  · simp at call
  cases Result.ok_injective call
  intro _ _ h
  cases h

theorem Goes.impossible [Read α] [Journal.Read α] {s : Stamp} (e) :
    Goes w a s (Result.fail e : Result α) := by
  intro z get
  simp at get

theorem Goes.done [Read α] [Journal.Read α] {s : Stamp} (z : α)
    (h : Step w a s (Read.get z) (Journal.Read.get z)) : Goes w a s (.ok z) := by
  intro _ get
  cases Result.ok_injective get
  exact h

/-- The reader passes a token that is not the end of the file. -/
private theorem passed {t : lexer.Token} {k : lexer.Kind} (on : OnTape w (stamp r))
    (kind : reader.Reader.is r k = .ok true) (live : k ≠ .EndOfFile)
    (step : reader.Reader.advance r = .ok (t,v)) :
    v.at.val = r.at.val + 1 ∧ OnTape w (stamp v) := by
  have real := Meter.aligned on
  have le : r.at.val ≤ r.tape.end.val := by rw [real.last]; exact on.2
  obtain ⟨eq,next⟩ := Recovery.movement (r := r) real.toAligned le
  have check := Recovery.check (r := r) real.toAligned k
  have same := of_decide_eq_true (Result.ok_injective (check.symm.trans kind))
  have short := Nat.lt_of_not_ge (mt (w.s.page.final r.at.val).mpr (by rw [same]; exact live))
  refine ⟨?_,(Journal.advance r _ step).bound on⟩
  cases Result.ok_injective (eq.symm.trans step)
  rw [next]
  omega

private abbrev Counts (w : Driver.SourceFile) (p : Parser) (x : grammar.Run) :=
  Returns (fun out : reader.Reader × raw.Tree × alloc.vec.Vec decimal.Magnitude ×
      declarations.Declarations × parser.Stack × Option raw.Node × grammar.Run =>
    OnTape w (stamp p.input) →
      p.input.at.val + out.2.2.2.2.2.2.count.val ≤ out.1.at.val + x.count.val)

private theorem tildes_loop : ∀ p x, Counts w p x (grammar.Parser.tildes_loop p x) := by
  apply grammar.Parser.tildes_loop.fixpoint_induct
    (motive := fun loop => ∀ p x, Counts w p x (loop p x))
  · frame_admissible
  intro loop ih p x out run on
  dsimp only at run
  obtain ⟨tilde,is,run⟩ := returned run
  cases tilde
  · cases Result.ok_injective run
    exact le_rfl
  obtain ⟨same,_,run⟩ := returned run
  cases same
  · cases Result.ok_injective run
    exact le_rfl
  obtain ⟨⟨t,r⟩,step,run⟩ := returned run
  obtain ⟨y,add,run⟩ := returned run
  obtain ⟨moved,next⟩ := passed on is (by simp) step
  have more := ih {p with input := r} y out run next
  have count : y.count.val ≤ x.count.val + 1 := by
    rw [grammar.append] at add
    simp only [lift,bind_ok] at add
    have small : (core.num.Usize.saturating_add x.count 1#usize).val ≤ x.count.val + 1 := by
      rw [Structural.saturated]
      exact Nat.min_le_right _ _
    split at add
    · obtain ⟨_,_,add⟩ := returned add
      cases Result.ok_injective add
      exact small
    cases Result.ok_injective add
    exact small
  change r.at.val + _ ≤ _ at more
  omega

/-- The count of a run is paid by the tokens of that run. -/
theorem run_paid {t x} (run : grammar.Parser.tildes p t = .ok (x,q))
    (on : OnTape w (stamp p.input)) :
    p.input.at.val + x.count.val ≤ q.input.at.val ∧ OnTape w (stamp q.input) ∧
      q.tree = p.tree := by
  refine ⟨?_,(Journal.tildes p t _ run).bound on,(Uses.Expr.tildes run).tree⟩
  rw [grammar.Parser.tildes] at run
  obtain ⟨⟨_,_,_,_,_,_,_⟩,loop,run⟩ := returned run
  have := tildes_loop _ _ _ loop on
  cases Result.ok_injective run
  exact this

/-- A new name pays for its marks with the tokens after the old sum. -/
theorem reference {t g pos att k} (run : grammar.Parser.reference p t g pos att = .ok (k,q))
    (on : OnTape w (stamp p.input)) (paid : Paid p.tree.nodes.val n)
    (room : n + g.prefix.val + g.suffix.val ≤ p.input.at.val) :
    OnTape w (stamp q.input) ∧ Paid q.tree.nodes.val q.input.at.val := by
  have moved := Journal.reference p t g pos att _ run
  refine ⟨moved.bound on,?_⟩
  have index : p.input.at.val ≤ q.input.at.val := moved.index
  rw [grammar.Parser.reference.eq_def] at run
  obtain ⟨⟨inner,c⟩,make,run⟩ := returned run
  have first := emit _ _ _ rfl (fun _ _ h => by cases h) _ make
  have single : c.nodes.val[inner.val]? = some ⟨.Resolve t.span,some t.span,some t.span,0#usize⟩ ∧
      inner.val = p.tree.nodes.val.length := by
    simp only [raw.Tree.emit,raw.Tree.push_expr] at make
    obtain ⟨u,push,make⟩ := returned make
    cases Result.ok_injective make
    refine ⟨?_,by simp⟩
    change u.val[(alloc.vec.Vec.len p.tree.nodes).val]? = _
    rw [Host.pushedAny push]
    simp
  have wrapped : ∀ k d, raw.Tree.emit c (.Grace inner g) (some pos) 0#usize = .ok (k,d) →
      Paid d.nodes.val q.input.at.val := by
    intro k d wrap
    obtain ⟨known,nodup,all,named,sum⟩ := paid
    simp only [raw.Tree.emit,raw.Tree.push_expr] at wrap
    obtain ⟨u,push,wrap⟩ := returned wrap
    cases Result.ok_injective wrap
    have grown : ∀ (i : Nat) e, c.nodes.val[i]? = some e → u.val[i]? = some e := by
      intro i e read
      rw [Host.pushedAny push,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose,
        read]
    refine ⟨(inner.val,g.prefix.val + g.suffix.val) :: known,?_,?_,?_,?_⟩
    · refine List.nodup_cons.mpr ⟨fun hit => ?_,nodup⟩
      obtain ⟨y,mem,same⟩ := List.mem_map.mp hit
      obtain ⟨e,_,read,_⟩ := named y mem
      have := (List.getElem?_eq_some_iff.mp read).choose
      have same : y.1 = inner.val := same
      omega
    · intro e mem x h form
      change e ∈ u.val at mem
      rw [Host.pushedAny push] at mem
      rcases List.mem_append.mp mem with old | new
      · obtain ⟨d,early,same⟩ := first.same e old x h form
        exact List.mem_cons_of_mem _ (all d early x h same)
      cases List.mem_singleton.mp new
      cases form
      exact List.mem_cons_self
    · intro y mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨_,_,grown _ _ single.1,rfl⟩
      obtain ⟨e,s,read,form⟩ := named y old
      exact ⟨e,s,grown _ _ (first.kept _ _ read),form⟩
    simp only [List.map_cons,List.sum_cons]
    omega
  split at run
  case' isTrue =>
    split at run
    case' isFalse =>
      split at run
      case isFalse =>
        cases Result.ok_injective run
        exact paid.grow first (by omega)
    all_goals
      obtain ⟨⟨_,_⟩,wrap,run⟩ := returned run
      cases Result.ok_injective run
      exact wrapped _ _ wrap
  obtain ⟨_,_,run⟩ := returned run
  cases Result.ok_injective run
  exact paid.grow first (by omega)

private theorem token {t : lexer.Token} {k : lexer.Kind} (read : reader.Reader.current r = .ok t)
    (same : lexer.Token.is t k = .ok true) : reader.Reader.is r k = .ok true := by
  rw [reader.Reader.is,read,bind_ok]
  exact same

/-- Taking ownership of the current token moves nothing. -/
private theorem owned {c : Bool} (run : (if c = true then .ok p else do
      let x ← reader.Reader.own p.input
      .ok {p with input := x}) = .ok q) (on : OnTape w (stamp p.input)) :
    OnTape w (stamp q.input) ∧ p.input.at.val ≤ q.input.at.val ∧ q.tree = p.tree := by
  cases c
  · obtain ⟨x,own,run⟩ := returned run
    have moved := Journal.own _ _ own
    cases Result.ok_injective run
    exact ⟨moved.bound on,moved.index,rfl⟩
  cases Result.ok_injective run
  exact ⟨on,le_rfl,rfl⟩

private theorem refused {pos issue span} {k : Parser}
    (run : (do
      let x ← reader.Reader.error k.input issue pos
      let y ← reader.Reader.own x
      expression.Parser.placeholder {k with input := y} span) = .ok q)
    (on : OnTape w (stamp k.input)) (paid : Paid k.tree.nodes.val k.input.at.val) :
    OnTape w (stamp q.input) ∧ Paid q.tree.nodes.val q.input.at.val := by
  obtain ⟨x,error,run⟩ := returned run
  obtain ⟨y,own,run⟩ := returned run
  have moved := (Journal.error _ _ _ _ error).trans (Journal.own _ _ own)
  exact Goes.call (placeholder _ _ rfl) (Journal.placeholder {k with input := y} _) q run
    (moved.bound on) (paid.grow (Ext.refl _) moved.index)

/-- A plain or marked name in an expression. -/
theorem spelling (p : Parser) :
    Goes w p.tree.nodes.val (stamp p.input) (grammar.Parser.name p) := by
  intro q run on paid
  change Paid p.tree.nodes.val p.input.at.val at paid
  change OnTape w (stamp q.input) ∧ Paid q.tree.nodes.val q.input.at.val
  rw [grammar.Parser.name.eq_def] at run
  obtain ⟨first,read,run⟩ := returned run
  obtain ⟨b,is,run⟩ := returned run
  cases b
  · obtain ⟨⟨_,r⟩,step,run⟩ := returned run
    obtain ⟨⟨suffix,p1⟩,tilde,run⟩ := returned run
    obtain ⟨p2,own,run⟩ := returned run
    obtain ⟨_,_,run⟩ := returned run
    obtain ⟨⟨_,p3⟩,refer,run⟩ := returned run
    have moved := Journal.advance _ _ step
    have index : p.input.at.val ≤ r.at.val := moved.index
    obtain ⟨count,live,tree⟩ := run_paid tilde (moved.bound on)
    obtain ⟨live,later,same⟩ := owned own live
    have := reference (n := p.input.at.val) refer live
      (by rw [same,tree]; exact paid) (by
        change r.at.val + _ ≤ _ at count
        change p.input.at.val + (0#usize).val + suffix.count.val ≤ _
        simp only [UScalar.ofNatCore_val_eq]
        omega)
    cases Result.ok_injective run
    exact this
  obtain ⟨⟨_,r⟩,step,run⟩ := returned run
  obtain ⟨⟨run1,p1⟩,tilde,run⟩ := returned run
  obtain ⟨moved,live⟩ := passed on (token read is) (by simp) step
  obtain ⟨count,live,tree⟩ := run_paid tilde live
  change r.at.val + _ ≤ _ at count
  have kept : Paid p1.tree.nodes.val p1.input.at.val := by
    rw [tree]
    exact paid.grow (Ext.refl _) (by omega)
  obtain ⟨b1,_,run⟩ := returned run
  cases b1
  · obtain ⟨_,_,run⟩ := returned run
    exact refused run live kept
  obtain ⟨b2,_,run⟩ := returned run
  cases b2
  · obtain ⟨_,_,run⟩ := returned run
    exact refused run live kept
  obtain ⟨attached,_,run⟩ := returned run
  obtain ⟨before,add,run⟩ := returned run
  obtain ⟨⟨_,r1⟩,step1,run⟩ := returned run
  obtain ⟨⟨suffix,p2⟩,tilde1,run⟩ := returned run
  obtain ⟨p3,own,run⟩ := returned run
  obtain ⟨_,_,run⟩ := returned run
  have further := Journal.advance _ _ step1
  have index : p1.input.at.val ≤ r1.at.val := further.index
  obtain ⟨count1,live1,tree1⟩ := run_paid tilde1 (further.bound live)
  change r1.at.val + _ ≤ _ at count1
  obtain ⟨live2,later,same⟩ := owned own live1
  have small : before.val ≤ run1.count.val + 1 := by
    cases Result.ok_injective add
    rw [Structural.saturated]
    exact Nat.min_le_right _ _
  have final : ∀ {t pos att k} {z : Parser}, grammar.Parser.reference p3 t
      {«prefix» := before, suffix := suffix.count} pos att = .ok (k,z) →
      OnTape w (stamp z.input) ∧ Paid z.tree.nodes.val z.input.at.val := by
    intro t pos att k z refer
    refine reference (n := p.input.at.val) refer live2 (by rw [same,tree1,tree]; exact paid) ?_
    change p.input.at.val + before.val + suffix.count.val ≤ _
    omega
  cases attached <;>
  · obtain ⟨⟨_,p4⟩,refer,run⟩ := returned run
    have := final refer
    cases Result.ok_injective run
    exact this

end RustM4.Configured.SourceReachedSettlement.Marks
