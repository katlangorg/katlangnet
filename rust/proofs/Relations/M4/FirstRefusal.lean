import Relations.M4.Architecture

/-! Which occurrence supplies the first structural refusal. The history
records just the set of vertices already reached and the active ancestors.
Completed heights are the least bounds in the independent graph judgement.
There are no work stacks, memo indices or stored heights in this relation. -/

namespace RustM4.Structural

open Aeneas.Std katlang_kernel

abbrev Reached := Part → Prop
abbrev Place := Option graph.Site

def includePart (known : Reached) (p : Part) : Reached := fun x => known x ∨ x = p

inductive Probe (d : Diagram) (cap : Usize) (known : Reached) (path : List Part)
    (p : Part) (prior : Nat) (nearest : Place) : Option preflight.Rejection → Prop where
  | absent : ¬known p → Probe d cap known path p prior nearest none
  | cycle : known p → p ∈ path → Probe d cap known path p prior nearest (some (.Cycle nearest))
  | height {a} : known p → p ∉ path → ExactHeight d p a →
      Probe d cap known path p prior nearest
        (if cap.val < prior + a then some (.Depth cap nearest) else none)

/-- A shared bundle reports the first active or over-budget row in
written order. A later fault cannot replace that location. -/
inductive FirstFault (g : graph.Graph) (q : Profile) (d : Diagram) (cap : Usize)
    (known : Reached) (path : List Part) (p : Part) (prior : Nat) (near : Place) :
    List graph.Node → Option preflight.Rejection → Prop where
  | nil : FirstFault g q d cap known path p prior near [] none
  | stop {x xs site err} :
      Charge g q near (.Expr x) (d.weight (.Expr x)) site →
      Probe d cap known path (.Expr x) (min Usize.max (prior + d.extra p (.Expr x))) site (some err) →
      FirstFault g q d cap known path p prior near (x::xs) (some err)
  | next {x xs site out} :
      Charge g q near (.Expr x) (d.weight (.Expr x)) site →
      Probe d cap known path (.Expr x) (min Usize.max (prior + d.extra p (.Expr x))) site none →
      FirstFault g q d cap known path p prior near xs out →
      FirstFault g q d cap known path p prior near (x::xs) out

def Revisit (g : graph.Graph) (q : Profile) (d : Diagram) (cap : Usize)
    (known : Reached) (path : List Part) (p : Part) (prior : Nat) (near : Place)
    (err : preflight.Rejection) : Prop :=
  match p with
  | .Rows i b =>
    ∃ v out, g.rows.val[i.val]? = some v ∧
      FirstFault g q d cap known path (.Rows i b) prior near v.val out ∧
      err = out.getD (.Depth cap near)
  | _ =>
    ∃ site out, Charge g q near p (d.weight p) site ∧
      Probe d cap known path p prior site out ∧ err = out.getD (.Depth cap near)

inductive TraceEnd where
  | returned (known : Reached)
  | blocked (err : preflight.Rejection)

def descent (q : Profile) (e : Arc) (near : Place) :=
  match q with
  | .Source => anchored e.site near
  | _ => near

/-- At entry there is no pending child list. On first entry follow
all edges in order. A successful child supplies exactly the history
used to inspect its next sibling. A failure ends this derivation. -/
inductive Traversal (g : graph.Graph) (q : Profile) (d : Diagram) (cap : Usize) :
    List Part → Part → Nat → Place → Option (List Arc) → Reached → TraceEnd → Prop where
  | reuse {path p prior near known h} : known p → p ∉ path → ExactHeight d p h →
      prior + h ≤ cap.val →
      Traversal g q d cap path p prior near none known (.returned known)
  | repeatFault {path p prior near known err} :
      known p → (p ∈ path ∨ ∃ h, ExactHeight d p h ∧ cap.val < prior + h) →
      Revisit g q d cap known path p prior near err →
      Traversal g q d cap path p prior near none known (.blocked err)
  | exceeds {path p prior near known site} : ¬known p →
      Charge g q near p (d.weight p) site → cap.val < prior + d.weight p →
      Traversal g q d cap path p prior near none known (.blocked (.Depth cap site))
  | first {path p prior near known site result} : ¬known p →
      Charge g q near p (d.weight p) site → prior + d.weight p ≤ cap.val →
      Traversal g q d cap path p prior site (some (d.edges p)) (includePart known p) result →
      Traversal g q d cap path p prior near none known result
  | done {path p prior near known} :
      Traversal g q d cap path p prior near (some []) known (.returned known)
  | stop {path p prior near known err} {e : Arc} {es} :
      Traversal g q d cap (p::path) e.part
        (min Usize.max (prior + d.weight p + d.extra p e.part)) (descent q e near) none
        known (.blocked err) →
      Traversal g q d cap path p prior near (some (e::es)) known (.blocked err)
  | next {path p prior near known after result} {e : Arc} {es} :
      Traversal g q d cap (p::path) e.part
        (min Usize.max (prior + d.weight p + d.extra p e.part)) (descent q e near) none
        known (.returned after) →
      Traversal g q d cap path p prior near (some es) after result →
      Traversal g q d cap path p prior near (some (e::es)) known result

def FirstRefusal (g : graph.Graph) (q : Profile) (d : Diagram) (cap : Usize)
    (p : Part) (err : preflight.Rejection) : Prop :=
  Traversal g q d cap [] p 0 none none (fun _ => False) (.blocked err)

/-- A loaded composition first faces the raw threshold. At a smaller
height the source rule applies, with its own location policy. -/
def SourceFault (g : graph.Graph) (d : Diagram) (p : Part) (composed : Bool)
    (err : preflight.Rejection) : Prop :=
  (composed = true ∧ ¬Below d p 640 ∧ FirstRefusal g .Loaded d 640#usize p err) ∨
  ((composed = false ∨ Below d p 640) ∧ ¬Below d p 300 ∧ FirstRefusal g .Source d 300#usize p err)

end RustM4.Structural
