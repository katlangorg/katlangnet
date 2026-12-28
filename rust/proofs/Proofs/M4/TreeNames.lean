import Proofs.M4.DuplicateName
import Proofs.M4.TreeTour

/-! The repeated name that the declaration pass reports is the one of the
canonical rule: the first level in written order that repeats a name, and
its first repeated name. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel
open CoreTree (Item places occurs mine)
open Structural ParentGraph Admit.Walk

variable {g : graph.Graph} {acc : List host.Access} {l : Admit.Labels} {d : Network}
  {root p : preflight.Part}

def repeated (o : KatLang.DeclarationOccurrence) : Option KatLang.AdmissionViolation :=
  (KatLang.Algorithm.findDuplicatePropName.firstDuplicateName (o.props.map (·.name))).map
    KatLang.AdmissionViolation.duplicateProperty

def named (l : Admit.Labels) (g : graph.Graph) (m : graph.Member) : Option KatLang.AdmissionViolation :=
  Admit.means l g (.Duplicate m)

theorem second_mem {xs : List Duplicate.Site} {seen : List graph.Name} {x : Duplicate.Site}
    (h : Duplicate.second xs seen = some x) : x ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons y xs ih =>
    rw [Duplicate.second] at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

theorem repeated_known {m : graph.Member} (h : sameLevel g p = some m) : (named l g m).isSome := by
  rw [sameLevel,Duplicate.candidate] at h
  obtain ⟨x,hit,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨i,_,at'⟩ := List.mem_filterMap.mp (second_mem hit)
  obtain ⟨v,get,rfl⟩ := Option.map_eq_some_iff.mp at'
  rw [named,Admit.means,get]
  rfl

theorem bind_first {α β γ : Type} {f : α → Option β} {h : β → Option γ} {xs : List α}
    (total : ∀ x ∈ xs, ∀ b, f x = some b → (h b).isSome) :
    xs.findSome? (fun x => (f x).bind h) = (xs.findSome? f).bind h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.findSome?_cons,List.findSome?_cons]
    cases eq : f x with
    | none => exact ih fun y mem => total y (List.mem_cons_of_mem _ mem)
    | some b =>
      obtain ⟨c,hit⟩ := Option.isSome_iff_exists.mp (total x List.mem_cons_self b eq)
      simp [hit]

theorem filter_first {α β γ : Type} (f : α → Option β) (h : β → Option γ) (xs : List α) :
    (xs.filterMap f).findSome? h = xs.findSome? fun x => (f x).bind h := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.findSome?_cons]
    cases f x with
    | none => exact ih
    | some b => rw [List.findSome?_cons,ih]; rfl

theorem sites_view {ids : List graph.Member} {ds : List KatLang.PropDef}
    (view : View g acc l.word (.members ids) (.members ds)) :
    ∃ xs, ids.filterMap (site g) = xs ∧ List.Forall₂ (Duplicate.Reads g) ids xs ∧
      (xs.map Duplicate.Site.word).map l.word = ds.map (·.name) ∧
      ∀ n ∈ xs.map Duplicate.Site.word, Worded g l.word n := by
  induction ids generalizing ds with
  | nil => cases view; exact ⟨[],rfl,.nil,rfl,by simp⟩
  | cons m ids ih =>
    cases view with
    | @members_cons _ _ v a ds get titled _ _ rest =>
      obtain ⟨xs,eq,reads,same,all⟩ := ih rest
      refine ⟨⟨m,v.name⟩::xs,?_,.cons ⟨rfl,v,get,rfl⟩ reads,?_,?_⟩
      · rw [List.filterMap_cons,site,get,Option.map_some,eq]
      · simp only [List.map_cons,same,property]
      · intro n mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact titled
        · exact all n mem

theorem level_repeats (names : Words.Identifies g.names) {ids : List graph.Member}
    {ds : List KatLang.PropDef} (view : View g acc l.word (.members ids) (.members ds)) :
    (Duplicate.candidate (ids.filterMap (site g))).bind (named l g) =
      (KatLang.Algorithm.findDuplicatePropName.firstDuplicateName (ds.map (·.name))).map
        KatLang.AdmissionViolation.duplicateProperty := by
  obtain ⟨xs,eq,reads,same,all⟩ := sites_view view
  rw [eq,←same]
  exact Duplicate.translated
    (fun a one b two h => (word_eq names (all a one) (all b two)).mp h) reads

theorem watch_names (names : Words.Identifies g.names) :
    Watch g acc l.word d (fun p => (sameLevel g p).bind (named l g))
      (fun x => (mine x).bind repeated) where
  quiet := by
    intro p quiet
    cases p with
    | Head | Patterns => rfl
    | Body | Level | Expr | Rows => cases quiet
  agree := by
    intro p x _ twin
    cases twin with
    | expr | rows | head | patterns => rfl
    | @body i a view =>
      obtain ⟨x,get,_,_,props,_⟩ := parts view
      have level : group g (.Body i) = x.properties.val := by simp [group,stored,get]
      rw [sameLevel,level,level_repeats names props]
      cases a <;> rfl
    | @level q s view =>
      cases view with
      | @level _ v a ps xs os ds s get _ _ whole _ _ _ _ _ props _ =>
        have level : group g (.Level q) = a.properties.val := by simp [group,stored,get,whole.stored]
        rw [sameLevel,level,level_repeats names props]
        rfl

/-- The levels of the canonical tree of a submission have no rows. -/
theorem places_bare (table : Table g d) (here : p ∈ d.nodes) {x : Item}
    (twin : Twin g acc l.word p x) : ∀ y ∈ places x, CoreTree.Bare y := by
  intro y mem
  obtain ⟨q,_,_,twin'⟩ := places_twin table here twin y mem
  cases twin' with
  | level view => cases view; exact ⟨rfl,rfl⟩
  | _ => trivial

theorem repeats_follow (names : Words.Identifies g.names) (table : Table g d) (here : root ∈ d.nodes)
    {x : Item} (twin : Twin g acc l.word root x) {xs : List preflight.Part}
    (t : Tour d [] [root] xs) :
    (xs.findSome? (sameLevel g)).bind (named l g) = (occurs x).findSome? repeated := by
  rw [CoreTree.occurs_places x (places_bare table here twin),filter_first,
    ←bind_first fun _ _ _ h => repeated_known h]
  exact tour_first table (watch_names names) here twin t

end RustM4.HostTree
