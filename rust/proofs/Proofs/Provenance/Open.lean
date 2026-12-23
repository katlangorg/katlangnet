import Proofs.Provenance.Assignments

/-! Member path normalization and verification preserve the sites used for blame. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {loc id : Span} {e : Term} {f : Syntax.Form} {site : Syntax.Site}
  {es : List Term} {a : Syntax.Arm}

theorem siteNote (locOk : AtEdges s loc) (ok : TermAt s e) (why : Problem) (plain : Plain why)
    (ordinary : Host.flags (.simple why plain) = Host.noneSet := by rfl) :
    Ordinary s (complain loc e why plain) := ⟨(ok.extent.use locOk).present,ordinary⟩

theorem ungraceAt (locOk : AtEdges s loc) (ok : TermAt s e) :
    All (Ordinary s) (ungrace loc e).1 ∧ TermAt s (ungrace loc e).2 := by
  obtain ⟨f,site⟩ := e
  have inside := ok.form
  dsimp only [Syntax.Expression.form] at inside
  cases inside <;> try exact ⟨nil _,ok⟩
  exact ⟨single (siteNote locOk ok _ _),by assumption⟩

theorem normalizedAt (locOk : AtEdges s loc) (ok : TermAt s e) :
    All (Ordinary s) (normalized loc e).1 ∧ TermAt s (normalized loc e).2 := by
  induction e using normalized.induct loc with
  | case1 recv id args fb site _ _ _ _ _ _ ih =>
    cases ok with
    | mk x siteAt =>
      cases x with
      | dot atRecv atName _ atFb =>
        obtain ⟨log,base⟩ := ih atRecv
        obtain ⟨notes,next⟩ := ungraceAt locOk atFb
        rw [normalized]
        refine ⟨All.append (All.append ?_ log) notes,
          .mk (.dot base atName (nil _) next) siteAt⟩
        split
        · exact single ⟨(siteAt.1.use locOk).present,rfl⟩
        exact nil _
  | case2 e notDot =>
    rw [normalized.eq_def]
    split
    · grind
    exact ungraceAt locOk ok

theorem TermAt.leftmost (ok : TermAt s e) : TermAt s (Grammar.leftmost e) := by
  induction e using Grammar.leftmost.induct with
  | case1 recv id fb site ih =>
    rw [Grammar.leftmost]
    cases ok.form with | dot atRecv _ _ _ => exact ih atRecv
  | case2 e notDot => rw [Grammar.leftmost.eq_def];split <;> grind

theorem checkedAt (locOk : AtEdges s loc) (ok : TermAt s e) :
    All (Ordinary s) (checkTarget s loc e) := by
  unfold checkTarget
  dsimp only
  split <;> first
    | exact nil _
    | exact single (siteNote locOk ok.leftmost _ _)
    | (split <;> first
       | exact nil _
       | exact single ⟨(ok.leftmost.extent.use locOk).present,rfl⟩)

theorem normalizedList (locOk : AtEdges s loc) (ok : All (TermAt s) es) :
    let pairs := es.map (normalized loc)
    let forms := pairs.map Prod.snd
    All (Ordinary s) (pairs.flatMap Prod.fst ++ forms.flatMap (checkTarget s loc)) ∧
      All (TermAt s) forms := by
  have clean : All (fun pair : List Message × Term =>
      All (Ordinary s) pair.1 ∧ TermAt s pair.2) (es.map (normalized loc)) := by
    intro x h
    obtain ⟨e,mem,rfl⟩ := List.mem_map.mp h
    exact normalizedAt locOk (ok _ mem)
  have terms : All (TermAt s) ((es.map (normalized loc)).map Prod.snd) := by
    intro x h
    obtain ⟨pair,mem,rfl⟩ := List.mem_map.mp h
    exact (clean _ mem).2
  exact ⟨(clean.flat (fun _ x => x.1)).append (terms.flat fun _ a => checkedAt locOk a),terms⟩

end

/-! Open targets, their early reports and the open-in-group location. -/

section

variable {s : Source} {t u : Token} {site : Syntax.Site} {a : Syntax.Arm} {items : Items}

theorem PageOk.target (h : PageOk s) :
    Traced s (TermAt s) (Grammar.target s) := by
  unfold Grammar.target
  apply Traced.seq h.sourceToken
  intro t mem
  have atT := token mem
  split
  · exact .need trivial fun _ a => .pure a
  apply Traced.seq (h.literal mem)
  exact fun _ url => .pure (atT.term (.call (.mk .load ⟨blank _,blank _⟩) (single url)))

theorem PageOk.openList (h : PageOk s) :
    Traced s (All (TermAt s)) (Grammar.openList s) := by
  unfold Grammar.openList
  apply Traced.seq h.target
  intro x ok
  apply Traced.seq (seeIndex s)
  intro i _
  have site := h.word i
  repeat' first
    | exact Traced.pure (single ok)
    | exact Traced.need trivial fun _ a => .pure (All.cons ok a)
    | apply Traced.seq h.consume
    | apply Traced.seq (problem site _ _)
    | apply Traced.seq (claimHere s)
    | apply Traced.seq (starsAt s)
    | apply Traced.seq (seeIndex s)
    | apply Traced.seq (h.substitute _)
    | (intro)
    | dsimp only
    | split

set_option maxHeartbeats 1500000 in
theorem PageOk.openRule (h : PageOk s) (place : Place) (state : ItemsAt s items) :
    Traced s (ItemsAt s) (Grammar.openRule s place items) := by
  unfold Grammar.openRule
  apply Traced.seq h.peek
  intro t ok
  have flagged : ItemsAt s {items with opened := true} :=
    ⟨state.opens,state.members,state.groups,state.rows⟩
  apply Traced.optionally (items.opened = true) (problem ok _ _)
  apply Traced.optionally _ (problem ok _ _)
  apply Traced.seq h.consume
  intro _ _
  apply Traced.seq (seeIndex s)
  intro i _
  split
  · apply Traced.seq (h.substitute _)
    intro gap _
    repeat' first
      | exact Traced.pure flagged
      | apply Traced.seq (problem ok _ _)
      | (intro)
      | dsimp only
      | split
  apply Traced.need
  · trivial
  intro xs safe
  apply Traced.seq h.peek
  intro u last
  obtain ⟨reported,valid⟩ := normalizedList last safe
  apply Traced.seq (noteList reported)
  intro _ _
  have done : ItemsAt s {items with
        opened := true
        opens := items.opens ++ ((xs.map (normalized u.span)).map Prod.snd)} :=
    ⟨state.opens.append valid,state.members,state.groups,state.rows⟩
  split
  · apply Traced.seq h.prior
    intro x prior
    apply Traced.seq (problem (AtEdges.join ok prior) _ _)
    exact fun _ _ => .pure done
  exact .pure done

end

end RustM3.Provenance
