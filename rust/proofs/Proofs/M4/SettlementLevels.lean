import Proofs.M4.RootDeferred
import Relations.M4.Levels

/-! Promotion records inferred names. Settlement can also mark an open
as uncertain. Neither action can move a lexical level, change its parent
or register a new declaration. -/

namespace RustM4.Ownership.Settlement

open Aeneas.Std katlang_kernel

def position (l : scope.Level) : scope.Level := { l with uncertain_open := false }

structure Tracks (s initial : scope.Scopes) : Prop where
  levels : s.levels.val.map position = initial.levels.val.map position
  order : s.order = initial.order
  captures : s.captures = initial.captures
  properties : s.properties = initial.properties
  sites : s.sites = initial.sites

variable {s t initial : scope.Scopes}

theorem Tracks.refl (s : scope.Scopes) : Tracks s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem Tracks.same (h : Tracks s initial) (levels : t.levels = s.levels) (order : t.order = s.order)
    (captures : t.captures = s.captures) (properties : t.properties = s.properties)
    (sites : t.sites = s.sites) : Tracks t initial :=
  ⟨by rw [levels,h.levels],order.trans h.order,captures.trans h.captures,
    properties.trans h.properties,sites.trans h.sites⟩

theorem Tracks.flag (h : Tracks s initial) {id : graph.Instance} {l : scope.Level}
    (read : s.levels.val[id.val]? = some l) :
    Tracks (locate s id {l with uncertain_open := true}) initial := by
  refine ⟨Eq.trans ?_ h.levels,h.order,h.captures,h.properties,h.sites⟩
  obtain ⟨lt,atL⟩ := List.getElem?_eq_some_iff.mp read
  have stable : position {l with uncertain_open := true} = position l := rfl
  simp only [locate,RustM3.write_val,List.map_set]
  rw [stable,← atL]
  have ok : id.val < (s.levels.val.map position).length := by simpa using lt
  rw [← List.getElem_map position (h := ok),List.set_getElem_self]

theorem Tracks.length (h : Tracks s initial) : s.levels.val.length = initial.levels.val.length := by
  simpa only [List.length_map] using congrArg List.length h.levels

theorem Tracks.atRoot {root} (h : Tracks s initial) (r : RootIndex initial root) :
    RootIndex s root := by
  refine ⟨⟨by rw [h.order]; exact r.head,?_⟩,by rw [h.captures]; exact r.index⟩
  obtain ⟨l,get,kind⟩ := r.level
  have hit := congrArg (fun ls : List scope.Level => ls[root.val]?) h.levels
  simp only [List.getElem?_map,get,Option.map_some] at hit
  obtain ⟨v,read,same⟩ := Option.map_eq_some_iff.mp hit
  exact ⟨v,read,(congrArg scope.Level.ingress same).trans kind⟩

theorem Tracks.ranked {d} (h : Tracks s initial) (r : Ranked initial d) : Ranked s d := by
  constructor
  intro i l read p parent
  have hit := congrArg (fun ls : List scope.Level => ls[i.val]?) h.levels
  simp only [List.getElem?_map,read,Option.map_some] at hit
  obtain ⟨v,get,eq⟩ := Option.map_eq_some_iff.mp hit.symm
  rw [h.length]
  exact r.link i v get p ((congrArg scope.Level.parent eq).trans parent)

end RustM4.Ownership.Settlement
