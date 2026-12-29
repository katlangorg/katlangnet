import Proofs.M4.PlacementFrame
import Proofs.M4.AccessLineage
import Proofs.M4.HolderOrigins

/-! Transport the placement of holders through an elaboration which
preserves the module and assignment fields and the member table. The
root, rewritten terms, signatures, kinds and identities can change. -/

namespace RustM4.Access.Placement

open Aeneas.Std katlang_kernel Ownership RustM3.Projection

variable {g h : graph.Graph} {s t : scope.Scopes}

private theorem slot (f : Fixed g h) {i : Nat} {b} (read : h.bodies.val[i]? = some b) :
    ∃ a, g.bodies.val[i]? = some a ∧ mark a = mark b := by
  have eq := congrArg (fun ls : List (Option graph.Deconstruction × Option graph.Unit) => ls[i]?) f.bodies
  simp only [List.getElem?_map,read,Option.map_some] at eq
  exact Option.map_eq_some_iff.mp eq.symm

private theorem heldAt (f : Fixed g h) (i : Nat) : Holder h i ↔ Holder g i := by
  have fields : h.bodies.val.map (·.assignment) = g.bodies.val.map (·.assignment) := by
    simpa only [List.map_map,Function.comp_def,mark] using congrArg (List.map Prod.fst) f.bodies
  have eq := congrArg (fun ls : List (Option graph.Deconstruction) => ls[i]?) fields
  simp only [List.getElem?_map] at eq
  have flat : h.bodies.val[i]?.bind (·.assignment) = g.bodies.val[i]?.bind (·.assignment) := by
    cases a : h.bodies.val[i]? <;> cases b : g.bodies.val[i]? <;>
      simp [a,b] at eq ⊢
    exact eq
  unfold Holder
  rw [flat]

private theorem authorAt (f : Fixed g h) (i p) : Writer h i p ↔ Writer g i p := by
  rw [Writer,Writer,heldAt f,f.members]

private theorem earlier (orig : Lineage s t h) (size : s.levels.val.length = h.bodies.val.length)
    {i : Nat} {l} (read : t.levels.val[i]? = some l) :
    ∃ old, s.levels.val[i]? = some old ∧ old.parent = l.parent ∧ old.ingress = l.ingress := by
  have table := orig.placement
  rw [size,Nat.sub_self,List.replicate_zero,List.append_nil] at table
  have eq := congrArg (fun ls : List scope.Level => ls[i]?) table
  simp only [List.getElem?_map,read,Option.map_some] at eq
  obtain ⟨old,hit,same⟩ := Option.map_eq_some_iff.mp eq.symm
  have up := congrArg scope.Level.parent same
  have kind := congrArg scope.Level.ingress same
  exact ⟨old,hit,up,kind⟩

private theorem originalSite (orig : Lineage s t h) {j : Nat} {q}
    (stored : t.sites.val[j]?.join = some q) : s.sites.val[j]?.join = some q := by
  obtain ⟨_,sites⟩ := orig.sites
  rw [sites] at stored
  by_cases lt : j < s.sites.val.length
  · rwa [List.getElem?_append_left lt] at stored
  rw [List.getElem?_append_right (Nat.le_of_not_gt lt)] at stored
  simp [List.getElem?_replicate] at stored
  split at stored <;> cases stored

theorem transfer (f : Fixed g h) (orig : Lineage s t h)
    (size : s.levels.val.length = g.bodies.val.length) (form : Hoisting g s) : Hoisting h t := by
  have old := fun {i : Nat} {l} (hit : t.levels.val[i]? = some l) =>
    earlier orig (size.trans f.length.symm) hit
  constructor
  · intro i p wr
    obtain ⟨bound,off,unique⟩ := form.owner i p ((authorAt f _ _).mp wr)
    exact ⟨by rwa [f.length],fun held => off ((heldAt f _).mp held),
      fun q hit => unique q ((authorAt f _ _).mp hit)⟩
  · intro i l read held
    obtain ⟨v,get,up,ing⟩ := old read
    rw [←up,←ing]
    exact form.unused _ _ get ((heldAt f _).mp held)
  · intro i l read p parent held
    obtain ⟨v,get,up,_⟩ := old read
    exact form.outside _ _ get p (up.trans parent) ((heldAt f _).mp held)
  intro i b l j q atB read normal block stored
  obtain ⟨v,get,up,ing⟩ := old read
  obtain ⟨a,prior,eq⟩ := slot f atB
  have plain : a.module = none := (congrArg Prod.snd eq).trans normal
  rw [←up]
  rcases form.block _ _ _ _ _ prior get plain (ing.trans block) (originalSite orig stored)
    with own | ⟨p,edge,writer⟩
  · exact .inl own
  exact .inr ⟨p,edge,(authorAt f _ _).mpr writer⟩

theorem published {text cap profile ops policy inputs a id}
    (call : with_modules text cap profile ops policy inputs = .ok a)
    (root : a.root = some id) (ok : Eligible a) {l}
    (load : acquire text a.document profile ops policy inputs = .ok l)
    (bounds : Traversable l.program l.prelude l.root) (data : Addresses l.program)
    (roots : Roots l.program l.prelude l.root) (writers : Authors l.program)
    (f : Fixed l.program a.program) : Forest (physical a.program a.scopes) := by
  obtain ⟨_,finish,_⟩ := construction call root ok
  refine finish l load bounds (le_of_eq f.length.symm) ?_
  have room : ¬Loading.Over text inputs := by
    intro over
    cases (Route.refused_root call over).hidden.symm.trans root
  have present := (Route.entry call room).2.2.2.mpr ⟨ok,by rw [root]; rfl⟩
  obtain ⟨v,verdict⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨_,_,read,built,parents⟩ := lineage call verdict
  cases Result.ok_injective (read.symm.trans load)
  obtain ⟨_,_,_,size,_⟩ := built_table bounds built
  exact transfer f parents size (located data roots writers bounds built)

end RustM4.Access.Placement
