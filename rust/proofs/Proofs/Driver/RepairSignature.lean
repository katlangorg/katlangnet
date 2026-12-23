import Proofs.Driver.ClausePatterns
import Proofs.Driver.ErrorPrefix
import Proofs.Driver.ReplacePatterns
import Proofs.Driver.ReadLevels

/-! Excess collectors take diagnostic priority over repeated collector names. -/

namespace RustM3.Driver

open Aeneas.Std katlang_kernel RustM2 parser Storage
open diagnostics lexer reader Grammar parser signatures

section

variable {w : SourceFile} {r : Mask} {t : raw.Tree} {p a : Point} {v z : Reader}

variable {ps : List Pat}

variable {id : source.Span} {h : Head}

def checkedCollectors (s : Source) (id : source.Span) (ps : List Pat) : Judgement Unit := do
  if excess ps then issue .MultipleCollectors id
  else if repeated s ps matchesCollect then issue .RepeatedCollectorName id

def collectorError (v : Reader) (id : source.Span) (h : Head) : Result Reader :=
  if h.excess then Reader.error v .MultipleCollectors id
  else if h.repeated_collector then Reader.error v .RepeatedCollectorName id
  else .ok v

theorem collectorIssue (initial : At w r t p v) (id : source.Span)
    (correct : MeasuredHead w.s ps h) (room : Space w p) :
    ∃ a z, collectorError v id h = .ok z ∧ At w r t a z ∧
      Read w (checkedCollectors w.s id ps) p a () ∧
      a.index = p.index ∧ p.errors ≤ a.errors ∧ Motion p a 1 := by
  unfold collectorError checkedCollectors
  rw [correct.too]
  cases many : excess ps with
  | true =>
    obtain ⟨n,run,ok⟩ := initial.issue room .MultipleCollectors id
    exact ⟨_,_,run,ok,error w p .MultipleCollectors id,rfl,grows le_rfl,Motion.report _ _⟩
  | false =>
    rw [correct.duplicate many]
    cases repeated w.s ps matchesCollect with
    | true =>
      obtain ⟨n,run,ok⟩ := initial.issue room .RepeatedCollectorName id
      exact ⟨_,_,run,ok,error w p .RepeatedCollectorName id,rfl,grows le_rfl,Motion.report _ _⟩
    | false =>
      exact ⟨_,_,rfl,initial,.value _ _,rfl,le_rfl,(Motion.stay _).weaken (by decide)⟩

def afterCollectors (s : Source) (id : source.Span) (ps : List Pat) : Judgement (List Pat) := do
  let remove := removeMeta s ps
  if remove then issue .InvalidMeta id
  pure (repair remove false ps)

theorem splitChecks (s : Source) (id : source.Span) (ps : List Pat) :
    checkedHead s id ps = (checkedCollectors s id ps >>= fun _ => afterCollectors s id ps) := by
  unfold checkedHead checkedCollectors afterCollectors
  cases excess ps <;> cases repeated s ps matchesCollect <;> rfl

end

/-! Only meta positions change on the second pass. -/

section

variable {t u : raw.Tree} {v : Reader}

variable {ps : List Pat} {x : Pat} {i : Nat}

variable {id : raw.Patterns} {vs : Vec raw.Pattern} {x' : raw.Pattern} {n : Usize}
  {rs ss : List raw.Pattern} {seen : Bool}

def noMeta : raw.Pattern → raw.Pattern
  | .Bind ⟨loc,.Meta⟩ => .Bind ⟨loc,.Fixed⟩
  | other => other

def toBinder : Syntax.NameKind → raw.Binder
  | .fixed => .Fixed
  | .collect loc => .Collect loc
  | .metaRef => .Meta

theorem readBinder {id : source.Span} {kind : Syntax.NameKind}
    (h : Label i x' (.bind id kind)) : x' = .Bind ⟨id,toBinder kind⟩ := by
  cases h with
  | @bind b => obtain ⟨loc,form⟩ := b;cases form <;> rfl

theorem sameLabel (h : Label i x' (repairedItem false seen x)) :
    Label i (noMeta x') (repairedItem true seen x) := by
  cases x with
  | bind loc form =>
    cases form <;> cases seen <;> simp only [repairedItem] at h ⊢
    all_goals rw [readBinder h]
    all_goals first | exact .bind (b := ⟨loc,.Fixed⟩) | rename_i mark;exact .bind (b := ⟨loc,.Collect mark⟩)
  | list ps s => simp only [repairedItem] at h;cases h with | list eq => exact .list eq
  | seq ps s => simp only [repairedItem] at h;cases h with | seq eq => exact .seq eq
  | _ => simp only [repairedItem] at h;cases h;constructor

theorem clearStep
    (site : t.patterns.val[id.val]? = some vs)
    (list : vs.val = rs ++ x'::ss) (pos : n.val = rs.length) :
    ∃ u v, Patch t id u ∧ u.patterns.val[id.val]? = some v ∧ v.val = rs ++ noMeta x'::ss ∧
      remove_level_meta_loop t id n = remove_level_meta_loop u id (Layout.inc n) := by
  have read : vs.val[n.val]? = some x' := by simp [list,pos]
  have lt : n < Arena.fresh vs := by simp [UScalar.lt_equiv,Arena.index,pos,list]
  rw [remove_level_meta_loop,patternSize site,bind_ok,ite_eq_left lt,Fragment.selected site read]
  cases x' with
  | Bind b =>
    obtain ⟨loc,form⟩ := b
    cases form with
    | Meta =>
      obtain ⟨u,v,replace,patch,at',eq⟩ := retyped site list pos ⟨loc,.Fixed⟩
      exact ⟨u,v,patch,at',eq,by simp [replace,Layout.inc,lift]⟩
    | Fixed | Collect => exact ⟨t,vs,.refl _ _,site,list,by simp [Layout.inc,lift]⟩
  | _ => exact ⟨t,vs,.refl _ _,site,list,by simp [Layout.inc,lift]⟩

end

/-! Erasing meta on one list retains child addresses and all other lists. -/

section

variable {t u : raw.Tree} {v : Reader}

variable {qs : List Pat} {x : Pat} {i : Nat}

variable {id idx : Usize} {rest prev : List raw.Pattern} {vs : Vec raw.Pattern} {seen : Bool}

theorem clearCells (cells : Cells i rest (repair false seen qs))
    (site : t.patterns.val[id.val]? = some vs) (list : vs.val = prev ++ rest)
    (pos : idx.val = prev.length) :
    ∃ u v rs, remove_level_meta_loop t id idx = .ok u ∧ Patch t id u ∧
      u.patterns.val[id.val]? = some v ∧ v.val = prev ++ rs ∧
      Cells i rs (repair true seen qs) := by
  induction qs generalizing i rest seen t vs prev idx with
  | nil =>
    simp only [repair] at cells
    cases cells
    have done : ¬idx < Arena.fresh vs := by simp [UScalar.lt_equiv,Arena.index,list,pos]
    refine ⟨t,vs,[],?_,.refl _ _,site,list,.nil⟩
    rw [remove_level_meta_loop,patternSize site,bind_ok,ite_eq_right done]
  | cons x xs ih =>
    rw [repair] at cells ⊢
    cases cells with
    | @cons _ y ys _ _ label tail =>
      have lt : idx.val < Usize.max := lt_of_lt_of_le (by simp [list,pos]) vs.property
      obtain ⟨u,v,patch,place,newList,step⟩ := clearStep site list pos
      obtain ⟨final,v',rs,run,same,stored,all,next⟩ := ih tail place
        (prev := prev++[noMeta y]) (by simpa using newList) (idx := Layout.inc idx)
        (by simp [Layout.inc_val idx lt,pos])
      refine ⟨final,v',noMeta y::rs,step.trans run,patch.thenPatch same,stored,by simpa using all,
        .cons (sameLabel label) ?_⟩
      simpa only [childRepair,List.length_map] using next

theorem clearRow (cells : Cells (id.val+1) vs.val (repair false false qs))
    (site : t.patterns.val[id.val]? = some vs) :
    ∃ u v, remove_level_meta t id = .ok u ∧ Patch t id u ∧
      u.patterns.val[id.val]? = some v ∧ Cells (id.val+1) v.val (repair true false qs) := by
  obtain ⟨u,v,rs,run,same,get,list,out⟩ :=
    clearCells (prev := []) (idx := 0#usize) cells site rfl rfl
  refine ⟨u,v,run,same,get,?_⟩
  rw [list,List.nil_append]
  exact out

end

/-! An invalid meta signature recovers all binding positions throughout the head. -/

section

variable {t u : raw.Tree} {v : Reader}

variable {ps : List Pat} {data : List (List Pat)}

variable {id : Usize}

theorem clearLevels (lists : Levels t id.val (data.map (repair false false)))
    (last : t.patterns.val.length = id.val + data.length) :
    ∃ u, Parser.signature_loop1 t id =
        .ok (u.nodes,u.bundles,u.links,u.bodies,u.patterns,u.groups) ∧
      Swept t id.val u ∧ Levels u id.val (data.map (repair true false)) := by
  induction data generalizing t id with
  | nil =>
    have done : ¬id < alloc.vec.Vec.len t.patterns := by simp [UScalar.lt_equiv,last]
    refine ⟨t,?_,.refl _ _,.nil _ _⟩
    rw [Parser.signature_loop1,ite_eq_right done]
  | cons row more ih =>
    rw [List.map_cons] at lists ⊢
    obtain ⟨v,get,read,tail⟩ := lists.split
    obtain ⟨q,vs,level,patch,place,newCells⟩ := clearRow read get
    have at' : id.val < t.patterns.val.length := (List.getElem?_eq_some_iff.mp get).choose
    have lt : id < alloc.vec.Vec.len t.patterns := by simpa [UScalar.lt_equiv] using at'
    have succ := Layout.inc_val id (lt_of_lt_of_le at' t.patterns.property)
    obtain ⟨u,over,sweep,known⟩ := ih (t := q)
      (id := Layout.inc id) (by rw [succ];exact patch.later tail)
      (by rw [patch.height,succ,last,List.length_cons];omega)
    rw [succ] at sweep known
    refine ⟨u,?_,Swept.next patch sweep,Levels.cons (sweep.before place (by omega)) newCells known⟩
    rw [Parser.signature_loop1,ite_eq_left lt,level]
    simpa only [lift,bind_ok,Layout.inc] using over

theorem clearHead (lists : Levels t id.val (levelsOf (interim ps)))
    (last : t.patterns.val.length = id.val + (levelsOf ps).length) :
    ∃ u, Parser.signature_loop1 t id =
        .ok (u.nodes,u.bundles,u.links,u.bodies,u.patterns,u.groups) ∧
      Swept t id.val u ∧ Levels u id.val (levelsOf (repair true false ps)) := by
  rw [←collected] at lists
  rw [show levelsOf (repair true false ps) = (levelsOf ps).map (repair true false) by
    simp only [levelsOf,restRepair,List.map_cons]]
  exact clearLevels lists last

end

end RustM3.Driver
