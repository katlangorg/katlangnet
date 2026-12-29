import Relations.M4.Directory

/-! Inspecting a waiting clause changes reachability, open dependencies
and the stability of an inferred list. Every ownership record and the
entire table of sites must survive unchanged. -/

namespace RustM4.Ownership.Deferred

open Aeneas.Std katlang_kernel

def permanent (l : scope.Level) : scope.Level :=
  {l with reaches := false, opens_module := false, fixed_list := false}

structure Preserved (s t : scope.Scopes) : Prop where
  properties : t.properties = s.properties
  captures : t.captures = s.captures
  indexed : t.indexed = s.indexed
  inferred : t.inferred = s.inferred
  sites : t.sites = s.sites
  order : t.order = s.order
  regions : t.regions = s.regions
  earlier : t.earlier = s.earlier
  start : t.start = s.start
  excluded : t.excluded = s.excluded
  levels : t.levels.val.map permanent = s.levels.val.map permanent

end RustM4.Ownership.Deferred
