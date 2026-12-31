import Proofs.M4.SourceCompareOperands
import Proofs.M4.SourceCloseAction

/-! The link under construction belongs to the current comparison.
Writing that link leaves earlier expressions and suspended actions
alone whenever neither refers to the same chain. -/

namespace RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs

open Aeneas.Std katlang_kernel parser SourceImage.Discovery SourceFormJobs SourceDeclaredJobs

variable {p q : Parser} {xs : List Action} {k : raw.Chain}

structure FreeLink (a : raw.Tree) (xs : List Action) (k : raw.Chain) : Prop where
  stored : ∀ e ∈ a.nodes.val, ∀ n, e.form ≠ .Comparison n k
  waiting : ∀ n d pos, Action.Expr (.Compare n (some k) d pos) ∉ xs

structure LinkUpdate (p q : Parser) (xs : List Action) (k : raw.Chain) : Prop where
  free : FreeLink p.tree xs k
  tree : q.tree = {p.tree with links := q.tree.links,nodes := q.tree.nodes}
  other : ∀ i : Nat, i ≠ k.val → q.tree.links.val[i]? = p.tree.links.val[i]?
  nodes : p.tree.nodes.val <+: q.tree.nodes.val

namespace LinkUpdate

private theorem same (u : LinkUpdate p q xs k) (n) {i : raw.Chain} (ne : i ≠ k) :
    uses q.tree (.Comparison n i) = uses p.tree (.Comparison n i) := by
  simp only [uses,u.other _ (fun h => ne (UScalar.eq_of_val_eq h))]

private theorem forms (u : LinkUpdate p q xs k) {e : raw.Expr}
    (mem : e ∈ p.tree.nodes.val) : uses q.tree e.form = uses p.tree e.form := by
  cases h : e.form with
  | Comparison n c =>
    apply u.same
    rintro rfl
    exact u.free.stored _ mem n h
  | Dot _ _ args _ => rw [u.tree]; cases args <;> rfl
  | _ => rw [u.tree]; rfl

private theorem read (u : LinkUpdate p q xs k) {i : Nat} {e : raw.Expr}
    (get : p.tree.nodes.val[i]? = some e) : q.tree.nodes.val[i]? = some e := by
  obtain ⟨_,eq⟩ := u.nodes
  rwa [←eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp get).choose]

theorem record (u : LinkUpdate p q xs k) (r) (prior : Original p.tree r) : Original q.tree r := by
  cases prior with
  | row get =>
    rw [←u.forms (List.mem_of_getElem? get)]
    exact .row (u.read get)
  | scope get =>
    rw [u.tree]
    exact .scope get

theorem paths (u : LinkUpdate p q xs k) {js} (prior : Covers p.tree js) :
    Covers q.tree js := by
  have bodies : q.tree.bodies = p.tree.bodies := by rw [u.tree]
  intro i s get nonempty
  obtain ⟨j,mem,path⟩ := prior i s (by rwa [←bodies]) nonempty
  refine ⟨j,mem,path.transport (fun _ e hit => ⟨e,u.read hit,?_⟩) (fun _ b hit => ?_)⟩
  · rw [u.forms (List.mem_of_getElem? hit)]
  refine ⟨b,by rwa [bodies],?_,fun d h => ⟨h,?_⟩⟩
  · rw [u.tree]; rfl
  rw [u.tree]
  cases d <;> rfl

theorem tail (u : LinkUpdate p q xs k) (tables : q.declarations.tables = p.declarations.tables) :
    parked q xs = parked p xs := by
  have heldEq (x) (mem : x ∈ xs) : held q.tree x = held p.tree x := by
    cases x with
    | Expr e =>
      cases e with
      | Compare n c d pos =>
        cases c with
        | none => rfl
        | some i =>
          exact u.same n (by rintro rfl;exact u.free.waiting n d pos mem)
      | Body how => cases how <;> rfl
      | _ => rw [u.tree]; rfl
    | Body d => rw [u.tree]; cases d <;> rfl
    | _ => rfl
  have flat (ys : List Action) (sub : ys ⊆ xs) :
      ys.flatMap (held q.tree) = ys.flatMap (held p.tree) := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      rw [List.flatMap_cons,List.flatMap_cons,heldEq y (sub List.mem_cons_self),
        ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  have dest : destinations q.tree = destinations p.tree := by
    funext d
    rw [u.tree]
    cases d <;> rfl
  simp only [parked,saved,flat xs (List.Subset.refl _),tables,waiting,declared,dest]

end LinkUpdate
end RustM4.SourceAdmission.SourceBranches.Expansion.ParserJobs
