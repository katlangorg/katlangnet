import Relations.M4.Offers

namespace RustM4.Lookup

open Aeneas.Std katlang_kernel Ownership «structure»

def Enumerated (f : Facts) (s : scope.Scopes) : Prop :=
  ∀ (i : graph.Instance) l, s.levels.val[i.val]? = some l →
    ∃ a, f.summaries.val[i.val]? = some a

structure Tier (g : graph.Graph) (s : scope.Scopes) (f : Facts) (i : graph.Instance)
    (n : graph.Name) (answer : Resolution) : Prop where
  providers : ∃ a ms closed, f.summaries.val[i.val]? = some a ∧
    Offers g s f n a.providers.val ms ∧
    (closed = true ↔ a.closed = true ∨ Entry f.absent i n ()) ∧ answer = decideAt i closed ms

inductive Opened (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Name) :
    List Row → Bool → Resolution → Prop
  | endOf (earlier : Bool) : Opened g s f n [] earlier (if earlier then .Pending else .Missing)
  | empty {r : Row} {rs earlier out} (missing : Tier g s f r.id n .Missing)
      (rest : Opened g s f n rs earlier out) : Opened g s f n (r::rs) earlier out
  | maybe {r : Row} {rs earlier out} (pending : Tier g s f r.id n .Pending)
      (rest : Opened g s f n rs true out) : Opened g s f n (r::rs) earlier out
  | hit {r : Row} {rs earlier out} (here : Tier g s f r.id n out)
      (present : out ≠ .Missing) (decided : out ≠ .Pending) :
      Opened g s f n (r::rs) earlier (if earlier then .Present else out)

def admits (mode : scope.Chain) (level : scope.Level) : Bool :=
  match mode, level.ingress with
  | .OpenHead, some .Root => false
  | _, _ => true

def Candidate (f : Facts) (s : scope.Scopes) (n : graph.Name) (mode : scope.Chain) (r : Row) : Prop :=
  admits mode r.data = true ∧
    (∃ a, f.summaries.val[r.id.val]? = some a ∧ a.complete = false) ∧
    ¬ Entry s.excluded r.id n () ∧ Entry f.candidates r.id n ()

def Gain (f : Facts) (s : scope.Scopes) (n : graph.Name) (mode : scope.Chain)
    (rs : List Row) (pending : Bool) :=
  pending = true ↔ ∃ r ∈ rs, Candidate f s n mode r

def suppress (pending : Bool) (out : Resolution) : Resolution :=
  if pending then match out with
    | .Missing | .Pending => .Pending
    | _ => .Present
  else out

inductive Answer (g : graph.Graph) (s : scope.Scopes) (f : Facts) (n : graph.Name)
    (word : KatLang.Ident) (rs : List Row) : scope.Chain → Resolution → Prop
  | input {mode i b} (atOwner : judgment rs mode word = some (.Parameter i b)) :
      Answer g s f n word rs mode (.Parameter i)
  | property {mode i m} (atOwner : judgment rs mode word = some (.Property i m))
      (available : mode = .Lexical ∨ m ≠ f.prelude.directive) :
      Answer g s f n word rs mode (.Direct m)
  | directive {i} (atOwner : judgment rs .OpenHead word = some (.Property i f.prelude.directive)) :
      Answer g s f n word rs .OpenHead .Missing
  /-- The head of an open target also waits for the inputs of its own body. -/
  | target {pending} (notOwned : judgment rs .OpenHead word = none)
      (gain : Gain f s n .OpenHead rs pending) :
      Answer g s f n word rs .OpenHead (if pending then .Pending else .Missing)
  | ordinary {pending out} (notOwned : judgment rs .Lexical word = none)
      (gain : Gain f s n .Lexical rs.tail pending) (openAt : Opened g s f n rs false out) :
      Answer g s f n word rs .Lexical (suppress pending out)

end RustM4.Lookup
