import Proofs.Provenance.Scope

/-! Inheritance of the nearest site, including a missing clause output. -/

namespace RustM3.Provenance

open Aeneas.Std katlang_kernel Grammar Storage lexer diagnostics

section

variable {s : Source} {t : Token} {loc : Span} {site : Syntax.Site} {hdr : Syntax.Head}
  {ps : List Pat}

inductive SpineAt (s : Source) : Spine → Prop where
  | join {weight : Nat} {nearest missing : Option Span} {children : List Spine} :
    HasEdges s nearest → HasEdges s missing → (∀ x ∈ children, SpineAt s x) →
    SpineAt s (.join weight nearest missing children)

theorem branchAt {xs : List Spine} (h : All (SpineAt s) xs) (n : Nat) :
    SpineAt s (branch n xs) := .join (blank s) (blank s) h

mutual
  theorem paramsAt (s : Source) (ps : List Pat) : SpineAt s (parameters ps) := by
    rw [parameters];exact branchAt (nestedSpines s ps) _
  theorem nestedSpines (s : Source) (ps : List Pat) : All (SpineAt s) (nested ps) := by
    cases ps with
    | nil => rw [nested];exact nil _
    | cons x xs =>
      cases x <;> rw [nested.eq_def] <;> first
        | exact nestedSpines s xs
        | exact All.cons (paramsAt s _) (nestedSpines s xs)
end

theorem anchorAt (h : HeadAt s hdr) (body : Syntax.Scope) : HasEdges s (anchor hdr body) := by
  unfold anchor
  split
  · have all := namesAt (flattenedAt _ h.patterns)
    generalize (flattened hdr.parameters).filterMap patternName = xs at *
    cases xs with
    | nil => exact h.nameSpan.present
    | cons x xs => exact all.head.present
  exact blank _

def EntryAt (s : Source) (x : Entry) := HasEdges s x.blame ∧ HasEdges s x.missing

mutual
  theorem routeAt (sp : Spine) (ok : SpineAt s sp) (depth : Nat) {near : Option Span}
      (good : HasEdges s near) : All (EntryAt s) (route depth near sp) := by
    cases sp with
    | join w loc missing xs =>
      cases ok with
      | join site due all =>
        have inherited : HasEdges s (loc.or near) := by cases loc <;> first | exact good | exact site
        rw [route]
        exact All.cons ⟨inherited,due⟩ (routesAt xs all _ inherited)
  theorem routesAt (xs : List Spine) (ok : All (SpineAt s) xs) (depth : Nat) {near : Option Span}
      (good : HasEdges s near) : All (EntryAt s) (routes depth near xs) := by
    cases xs with
    | nil => rw [routes];exact nil _
    | cons t ts =>
      rw [routes]
      exact (routeAt t ok.head depth good).append (routesAt ts ok.tail depth good)
end

end

/-! Structural measurement can only blame locations from the measured tree. -/

section

variable {s : Source} {loc id : Span} {e b : Term} {f : Syntax.Form} {site : Syntax.Site}
  {es os : List Term} {a : Syntax.Arm}

mutual
  theorem walkAt (e : Term) (ok : TermAt s e) : SpineAt s (walk e) := by
    cases e with
    | mk f loc =>
      cases ok with
      | mk form site =>
        rw [walk]
        exact .join site.1 (blank _) (childrenAt f form)
  theorem childrenAt (f : Syntax.Form) (ok : FormAt s f) : All (SpineAt s) (beneath f) := by
    cases f with
    | grace e _ _ | spread e _ | unary _ e =>
      rw [beneath]
      cases ok
      exact single (walkAt e (by assumption))
    | block b =>
      rw [beneath]
      cases ok
      exact single (branchAt (scopePaths b (by assumption)) _)
    | binary _ a b =>
      rw [beneath]
      cases ok
      exact All.cons (walkAt a (by assumption)) (single (walkAt b (by assumption)))
    | comparison a links =>
      rw [beneath]
      cases ok
      exact All.cons (walkAt a (by assumption)) (linkPaths links (by assumption))
    | project a xs | call a xs =>
      rw [beneath]
      cases ok
      exact All.cons (walkAt a (by assumption)) (termPaths xs (by assumption))
    | dot a id args b =>
      cases ok with
      | dot left _ vals right =>
        cases args with
        | none =>
          rw [beneath]
          exact All.cons (walkAt a left) (single (walkAt b right))
        | some xs =>
          rw [beneath]
          exact All.cons (walkAt a left) (All.cons (walkAt b right) (termPaths xs vals))
    | list xs | capture xs =>
      rw [beneath]
      cases ok
      exact termPaths xs (by assumption)
    | _ => rw [beneath.eq_def];exact nil _
  theorem linkPaths (xs : List Link) (ok : All (fun x : Link => TermAt s x.2) xs) :
      All (SpineAt s) (chain xs) := by
    cases xs with
    | nil => rw [chain];exact nil _
    | cons l xs =>
      obtain ⟨_,x⟩ := l
      rw [chain]
      exact All.cons (walkAt x ok.head) (linkPaths xs ok.tail)
  theorem termPaths (xs : List Term) (ok : All (TermAt s) xs) :
      All (SpineAt s) (terms xs) := by
    cases xs with
    | nil => rw [terms];exact nil _
    | cons x xs =>
      rw [terms]
      exact All.cons (walkAt x ok.head) (termPaths xs ok.tail)
  theorem scopePaths (b : Syntax.Scope) (ok : ScopeAt s b) : All (SpineAt s) (contents b) := by
    cases b with
    | mk os ds es _ =>
      cases ok with
      | mk o d e =>
        rw [contents]
        exact ((termPaths os o).append (memberPaths ds d)).append (termPaths es e)
  theorem memberPaths (ds : List Syntax.Declaration) (ok : All (DeclAt s) ds) :
      All (SpineAt s) (declarations ds) := by
    cases ds with
    | nil => rw [declarations];exact nil _
    | cons d ds =>
      have tail := memberPaths ds ok.tail
      have first := ok.head
      cases d with
      | single _ b _ _ =>
        cases first with
        | single _ h _ =>
          rw [declarations]
          exact All.cons (branchAt (scopePaths b h) _) tail
      | assignment _ _ _ b =>
        cases first with
        | assignment _ h =>
          rw [declarations]
          exact All.cons (branchAt (scopePaths b h) _) (All.cons (branchAt (nil _) _) tail)
      | clauses group arm rest =>
        obtain ⟨h,b⟩ := arm
        cases first with
        | clauses header more _ _ =>
          rw [declarations]
          have body := scopePaths b header.body
          have params := paramsAt s h.parameters
          apply All.cons _ tail
          cases group.kind with
          | Ordinary =>
            exact .join (blank _) (anchorAt header.head b) (body.append (single params))
          | Conditional =>
            exact branchAt (All.cons (branchAt (single params) _)
              (All.cons (branchAt body _) (alternativePaths rest more))) _
  theorem alternativePaths (arms : List Syntax.Arm) (ok : All (ArmAt s) arms) :
      All (SpineAt s) (alternatives arms) := by
    cases arms with
    | nil => rw [alternatives];exact nil _
    | cons a rest =>
      obtain ⟨h,b⟩ := a
      rw [alternatives]
      exact All.cons (branchAt (single (paramsAt s _)) _)
        (All.cons (branchAt (scopePaths b ok.head.body) _) (alternativePaths rest ok.tail))
end

end

end RustM3.Provenance
