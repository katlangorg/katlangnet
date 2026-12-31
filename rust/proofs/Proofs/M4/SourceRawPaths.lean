import Proofs.M4.SourceWrittenPaths

/-! Follow a raw edge backwards from a requested body. The last job may
be an expression. In particular a rebuilt open can name a different
expression while still reaching the same declaring scopes. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage.Discovery SourceDeclaredJobs SourceFormJobs

inductive Contains (t : raw.Tree) (b : raw.Body) : Job → Prop where
  | here : Contains t b (.body b)
  | field {i : raw.Body} {s j} : t.bodies.val[i.val]? = some s → j ∈ source_rows t s →
      Contains t b j → Contains t b (.body i)
  | member {i : raw.Body} {s x q} : t.bodies.val[i.val]? = some s →
      q ∈ s.declarations.val → x ∈ destinations t q →
      Contains t b (.body x) → Contains t b (.body i)
  | operand {n : raw.Node} {e j} : t.nodes.val[n.val]? = some e → j ∈ uses t e.form →
      Contains t b j → Contains t b (.row n)

namespace Contains

variable {d : raw.Document} {t : raw.Tree} {b root : raw.Body} {j : Job}
  {n : raw.Node} {e : raw.Expr}

theorem pursue (path : Contains d.tree b j) (seen : Pursued d j) : Pursued d (.body b) := by
  induction path with
  | here => exact seen
  | field get hit _ ih => exact ih (.field seen get hit)
  | member get m hit _ ih => exact ih (.member seen get m hit)
  | operand get hit _ ih => exact ih (.operand seen get hit)

theorem rewind (atRoot : d.root = some root) (seen : Pursued d j)
    (path : Contains d.tree b j) : Contains d.tree b (.body root) := by
  induction seen with
  | start get =>
    cases Option.some.inj (get.symm.trans atRoot)
    exact path
  | field _ get hit ih => exact ih (.field get hit path)
  | member _ get mem hit ih => exact ih (.member get mem hit path)
  | operand _ get hit ih => exact ih (.operand get hit path)

theorem at_root (start : d.root = some root) :
    Contains d.tree b (.body root) ↔ Pursued d (.body b) :=
  ⟨fun path => path.pursue (.start start),fun seen => rewind start seen .here⟩

theorem receiver {r x args fb} (get : t.nodes.val[n.val]? = some e)
    (dot : e.form = .Dot r x args fb) (path : Contains t b (.row r)) : Contains t b (.row n) := by
  apply operand get _ path
  rw [dot]
  cases args <;> exact List.mem_cons_self

theorem only_receiver {r x fb} (get : t.nodes.val[n.val]? = some e)
    (dot : e.form = .Dot r x none fb) (path : Contains t b (.row n)) : Contains t b (.row r) := by
  cases path with
  | operand read hit prior =>
    cases Option.some.inj (read.symm.trans get)
    rw [dot] at hit
    cases List.mem_singleton.mp hit
    exact prior

theorem marked {r marker} (get : t.nodes.val[n.val]? = some e)
    (grace : e.form = .Grace r marker) (path : Contains t b (.row r)) : Contains t b (.row n) := by
  exact operand get (by rw [grace];exact List.mem_cons_self) path

end Contains

end RustM4.SourceAdmission.SourceBranches
