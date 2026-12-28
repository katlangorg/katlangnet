import Proofs.M4.CoreTree

/-! The items of a canonical tree in written order, without the context
that the validation adds to them. The declaration levels of a tree are the
items that declare something. -/

namespace RustM4.CoreTree

open KatLang

/-- What stands directly below an item. -/
def parts (x : Item) : List Item := (below ⟨x,[],plain⟩).map (·.item)

theorem parts_below (j : Job) : (below j).map (·.item) = parts j.item := by
  obtain ⟨x,c,t⟩ := j
  cases x with
  | expr | rows | leaf => simp [parts,below]
  | level s => simp [parts,below,members,above]
  | body a => cases a <;> simp [parts,below,members,payload,above,List.map_flatMap]

/-- An item, then everything below it. -/
def places (x : Item) : List Item := (jobs ⟨x,[],plain⟩).map (·.item)

theorem items_flat {ys zs : List Job} (same : ys.map (·.item) = zs.map (·.item))
    (h : ∀ z ∈ zs, ∀ c t, (jobs ⟨z.item,c,t⟩).map (·.item) = (jobs z).map (·.item)) :
    ys.flatMap (fun y => (jobs y).map (·.item)) = zs.flatMap fun y => (jobs y).map (·.item) := by
  induction zs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => cases same
  | cons z zs ih =>
    cases ys with
    | nil => cases same
    | cons y ys =>
      obtain ⟨one,rest⟩ := List.cons.inj same
      rw [List.flatMap_cons,List.flatMap_cons,ih rest fun z mem => h z (List.mem_cons_of_mem _ mem)]
      obtain ⟨x,c,t⟩ := y
      cases one
      rw [h z List.mem_cons_self c t]

theorem jobs_places (j : Job) : (jobs j).map (·.item) = places j.item := by
  have all : ∀ c t, (jobs ⟨j.item,c,t⟩).map (·.item) = (jobs j).map (·.item) := by
    induction j using climb with
    | step j ih =>
      intro c t
      rw [jobs_eq,jobs_eq,List.map_cons,List.map_cons,List.map_flatMap,List.map_flatMap]
      congr 1
      refine items_flat ?_ ih
      rw [parts_below,parts_below]
  exact (all [] plain).symm

theorem places_eq (x : Item) : places x = x :: (parts x).flatMap places := by
  rw [places,jobs_eq,List.map_cons,List.map_flatMap,parts,List.flatMap_map]
  congr 1
  simp only [jobs_places]

theorem grow {P : Item → Prop} (step : ∀ x, (∀ y ∈ parts x, P y) → P x) (x : Item) : P x := by
  refine climb (P := fun j => P j.item) (fun j ih => step j.item fun y mem => ?_) ⟨x,[],plain⟩
  rw [←parts_below] at mem
  obtain ⟨z,there,rfl⟩ := List.mem_map.mp mem
  exact ih z there

theorem places_self (x : Item) : x ∈ places x := by
  rw [places_eq]
  exact List.mem_cons_self

theorem places_part {x y z : Item} (one : y ∈ parts x) (two : z ∈ places y) : z ∈ places x := by
  rw [places_eq]
  exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨y,one,two⟩)

/-! The declaration levels. -/

def occurs : Item → List DeclarationOccurrence
  | .expr e => declarationOccurrencesExpr e
  | .rows es => es.flatMap declarationOccurrencesExpr
  | .body a => declarationOccurrencesAlgorithm a
  | .level s => declarationOccurrencesScope s
  | .leaf => []

/-- The level that an item itself is. -/
def mine : Item → Option DeclarationOccurrence
  | .body (.builtin _) => none
  | .body a => some ⟨a.declarationId,some a,a.opens,a.props⟩
  | .level s => some ⟨s.declarationId,none,s.opens,s.props⟩
  | _ => none

/-- A supplied level has no rows and no clauses. -/
def Bare : Item → Prop
  | .level (.mk _ _ _ _ out bs _ _) => out = [] ∧ bs = []
  | _ => True

theorem attached {α β : Type} (xs : List α) (f : α → List β) :
    (xs.attach.flatMap fun x => f x.1) = xs.flatMap f := by
  rw [List.flatMap_subtype (g := f) (fun _ _ => rfl)]
  simp

theorem occurs_parts (x : Item) (h : Bare x) :
    occurs x = (mine x).toList ++ (parts x).flatMap occurs := by
  cases x with
  | leaf => rfl
  | rows es => simp [occurs,mine,parts,below,List.flatMap_map]
  | expr e =>
    rw [occurs,declarationOccurrencesExpr.eq_def]
    cases e with
    | dotMember t n f args => cases args <;> simp [mine,parts,below,terms,occurs]
    | _ => simp [mine,parts,below,terms,occurs,List.flatMap_map]
  | level s =>
    obtain ⟨p,ps,op,pr,out,bs,act,id⟩ := s
    obtain ⟨rfl,rfl⟩ := h
    rw [occurs,declarationOccurrencesScope.eq_def]
    cases p <;> simp [mine,parts,below,members,above,occurs,List.flatMap_map,ScopeCtx.opens,
      ScopeCtx.props,ScopeCtx.parent,ScopeCtx.declarationId]
  | body a =>
    rw [occurs,declarationOccurrencesAlgorithm.eq_def]
    cases a with
    | builtin b => simp [mine,parts,below,members,payload,above,occurs,Algorithm.opens,
        Algorithm.props,Algorithm.parent]
    | mk p ps op pr out id => cases p <;> simp [mine,parts,below,members,payload,above,occurs,
        Algorithm.opens,Algorithm.props,Algorithm.parent,Algorithm.declarationId,List.flatMap_map]
    | conditional p op bs id => cases p <;> simp [mine,parts,below,members,payload,above,occurs,
        Algorithm.opens,Algorithm.props,Algorithm.parent,Algorithm.declarationId,
        List.map_flatMap,List.flatMap_assoc]
    | «alias» p op pr e id r => cases p <;> simp [mine,parts,below,members,payload,above,occurs,
        Algorithm.opens,Algorithm.props,Algorithm.parent,Algorithm.declarationId,List.flatMap_map]

theorem occurs_places (x : Item) (h : ∀ y ∈ places x, Bare y) :
    occurs x = (places x).filterMap mine := by
  induction x using grow with
  | step x ih =>
    rw [occurs_parts x (h x (places_self x)),places_eq]
    have rest : (parts x).flatMap occurs = ((parts x).flatMap places).filterMap mine := by
      rw [List.filterMap_flatMap]
      rw [List.flatMap_def,List.flatMap_def]
      congr 1
      refine List.map_congr_left fun y mem => ?_
      exact ih y mem fun z there => h z (places_part mem there)
    rw [rest,List.filterMap_cons]
    cases mine x <;> rfl

end RustM4.CoreTree
