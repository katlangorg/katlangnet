import KatLangArityLaws.AliasDeclarations
import KatLangArityLaws.HeapInsertionCellsBorn

open KatLang KatLang.AdmittedSet KatLang.ActivationChainMinting
open KatLang.HeapInsertionProbeSettles KatLang.HeapInsertionCellsBorn

/-!
# From the declaration scan to the first public request

Restrict the deep predicate of the heap birth proof to the aliases collected on the actual
identified tree. The unrestricted bound comes from identification clearing activations.
The second input of this induction is inclusion in the production declaration collector.
-/

namespace KatLang.AliasPreparation

abbrev domain (program : Expr) : AliasDomain := ⟨some (Written program)⟩

private theorem sub_cons {x : DeclarationOccurrence} {xs ys : Levels} :
    x :: xs ⊆ ys ↔ x ∈ ys ∧ xs ⊆ ys := by
  simp [List.subset_def]

private theorem sub_append {xs ys zs : Levels} :
    xs ++ ys ⊆ zs ↔ xs ⊆ zs ∧ ys ⊆ zs := by
  simp [List.subset_def, or_imp, forall_and]

private abbrev parentLevels : Option ScopeCtx → Levels
  | none => []
  | some p => declarationOccurrencesScope p

private abbrev collected (e : Expr) := declarationOccurrencesExpr (identified e)

section
variable {program : Expr} {n : Nat}
mutual
  private theorem restrictExpr : ∀ e : Expr, @BExpr AliasDomain.unrestricted n e →
      declarationOccurrencesExpr e ⊆ collected program →
        @BExpr (domain program) n e
    | .param _, _, _ | .num _, _, _ | .stringLiteral _, _, _ | .boolLiteral _, _, _
    | .resolve _, _, _ | .emptySequence, _, _ => trivial
    | .unary _ a, h, d | .sequenceSpread a, h, d => by
      rw [declarationOccurrencesExpr] at d
      exact restrictExpr a h d
    | .algorithmExpr a, h, d => by
      rw [declarationOccurrencesExpr] at d
      exact restrictAlg a h d
    | .listLiteral xs, h, d | .capture xs, h, d => by
      simp only [declarationOccurrencesExpr, flat_attach] at d
      exact restrictExprs xs h d
    | .binary _ a b, h, d => by
      simp only [declarationOccurrencesExpr, sub_append] at d
      exact ⟨restrictExpr a h.1 d.1, restrictExpr b h.2 d.2⟩
    | .index a xs, h, d | .call a xs, h, d => by
      simp only [declarationOccurrencesExpr, flat_attach, sub_append] at d
      exact ⟨restrictExpr a h.1 d.1, restrictExprs xs h.2 d.2⟩
    | .comparison f ls, h, d => by
      simp only [declarationOccurrencesExpr, flat_field, sub_append] at d
      exact ⟨restrictExpr f h.1 d.1, restrictLinks ls h.2 d.2⟩
    | .dotMember a _ b none, h, d => by
      simp only [declarationOccurrencesExpr, sub_append] at d
      exact ⟨restrictExpr a h.1 d.1.1, restrictExpr b h.2.1 d.1.2, trivial⟩
    | .dotMember a _ b (some xs), h, d => by
      simp only [declarationOccurrencesExpr, flat_attach, sub_append] at d
      exact ⟨restrictExpr a h.1 d.1.1, restrictExpr b h.2.1 d.1.2, restrictExprs xs h.2.2 d.2⟩
  private theorem restrictExprs : ∀ xs : List Expr, @BExprs AliasDomain.unrestricted n xs →
      xs.flatMap declarationOccurrencesExpr ⊆ collected program →
        @BExprs (domain program) n xs
    | [], _, _ => trivial
    | x :: xs, h, d => by
      rw [List.flatMap_cons, sub_append] at d
      exact ⟨restrictExpr x h.1 d.1, restrictExprs xs h.2 d.2⟩
  private theorem restrictLinks : ∀ ls : List ComparisonLink,
      @deepLinks AliasDomain.unrestricted (boundLevel n) ls →
      ls.flatMap (fun x => declarationOccurrencesExpr x.operand) ⊆ collected program →
        @deepLinks (domain program) (boundLevel n) ls
    | [], _, _ => trivial
    | ⟨_,x⟩ :: xs, h, d => by
      rw [List.flatMap_cons, sub_append] at d
      exact ⟨restrictExpr x h.1 d.1, restrictLinks xs h.2 d.2⟩
  private theorem restrictAlg : ∀ a : Algorithm, @BAlg AliasDomain.unrestricted n a →
      declarationOccurrencesAlgorithm a ⊆ collected program →
        @BAlg (domain program) n a
    | .builtin _, _, _ => trivial
    | .mk p _ op pr out _, h, d => by
      rw [declarationOccurrencesAlgorithm.eq_def] at d
      simp only [sub_cons, sub_append, flat_field, flat_attach] at d
      exact ⟨restrictParent p h.1 d.2.2, restrictExprs op h.2.1 d.2.1.1.1,
        restrictProps pr h.2.2.1 d.2.1.1.2, restrictExprs out h.2.2.2 d.2.1.2⟩
    | .conditional p op bs _, h, d => by
      rw [declarationOccurrencesAlgorithm.eq_def] at d
      simp only [sub_cons, sub_append, flat_field, flat_attach] at d
      exact ⟨restrictParent p h.1 d.2.2, restrictExprs op h.2.1 d.2.1.1,
        restrictBranches bs h.2.2 d.2.1.2⟩
    | .alias p op pr t id r, h, d => by
      rw [declarationOccurrencesAlgorithm.eq_def] at d
      simp only [sub_cons, sub_append, flat_field, flat_attach] at d
      exact ⟨restrictParent p h.1 d.2.2, restrictExprs op h.2.1 d.2.1.1.1,
        restrictProps pr h.2.2.1 d.2.1.1.2, ⟨restrictExpr t h.2.2.2 d.2.1.2, show Written program id r from ⟨p, op, pr, t, d.1⟩⟩⟩
  private theorem restrictProps : ∀ ps : List PropDef, @BProps AliasDomain.unrestricted n ps →
      ps.flatMap (fun x => declarationOccurrencesAlgorithm x.alg) ⊆ collected program →
        @BProps (domain program) n ps
    | [], _, _ => trivial
    | ⟨_,a,_,_,_,_⟩ :: ps, h, d => by
      rw [List.flatMap_cons, sub_append] at d
      exact ⟨restrictAlg a h.1 d.1, restrictProps ps h.2 d.2⟩
  private theorem restrictBranches : ∀ bs : List CondBranch,
      @deepBranches AliasDomain.unrestricted (boundLevel n) bs →
      bs.flatMap (fun x => declarationOccurrencesAlgorithm x.body) ⊆ collected program →
        @deepBranches (domain program) (boundLevel n) bs
    | [], _, _ => trivial
    | ⟨_,a⟩ :: bs, h, d => by
      rw [List.flatMap_cons, sub_append] at d
      exact ⟨restrictAlg a h.1 d.1, restrictBranches bs h.2 d.2⟩
  private theorem restrictParent : ∀ p : Option ScopeCtx, @BChain AliasDomain.unrestricted n p →
      parentLevels p ⊆ collected program →
        @BChain (domain program) n p
    | none, _, _ => trivial
    | some s, h, d => restrictScope s h d
  private theorem restrictScope : ∀ s : ScopeCtx, @BScope AliasDomain.unrestricted n s →
      declarationOccurrencesScope s ⊆ collected program →
        @BScope (domain program) n s
    | .mk p _ op pr out bs _ _, h, d => by
      rw [declarationOccurrencesScope.eq_def] at d
      simp only [sub_cons, sub_append, flat_field, flat_attach] at d
      exact ⟨restrictParent p h.1 d.2.2, restrictExprs op h.2.1 d.2.1.1.1.1,
        restrictProps pr h.2.2.1 d.2.1.1.1.2, restrictExprs out h.2.2.2.1 d.2.1.1.2,
        restrictBranches bs h.2.2.2.2.1 d.2.1.2, h.2.2.2.2.2⟩
end
end

theorem prepared_entry (e : Expr) (rows : RootRowInputs) :
    @PublicEntry (domain e) (fun rec => PublicRunBridge.runResultWith rec e rows) := by
  apply @public_entry_of_prepared (domain e)
  intro top
  exact @restrictExpr e top _
    (bExpr_of_minted (w := ⟨fun _ => [], top⟩) (identified_minted _ _ 0)) (fun _ hx => hx)

end KatLang.AliasPreparation
