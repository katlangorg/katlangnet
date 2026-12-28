import Proofs.M4.AliasCheck
import Relations.M4.SubmissionRecord

/-! The shared alias in only_the_second_lexical_context_of_a_shared_alias_closes_a_cycle.
Names A and B have handles 0 and 1. The spelling index is irrelevant to
the chain judgment, which uses only handles. The two owners have separate
contexts, and there is just one graph node for each written alias target. -/

namespace RustM4.HostRules.ContextPair

open Aeneas.Std katlang_kernel

def pair (x y : Usize) : alloc.vec.Vec Usize :=
  .from [x,y] (by have := RustM2.room; simp only [List.length_cons,List.length_nil]; omega)

def frame (k : Usize) (b : host.Body) (ms : alloc.vec.Vec graph.Member) : graph.Algorithm :=
  Host.Input.payload ⟨k,⟨none,0#usize,.new _⟩,b⟩ ms (.new _)

def first : graph.Expression :=
  let loc := Host.Input.location (some ⟨33#usize,34#usize⟩)
  ⟨.Read 1#usize,loc,loc⟩

def last : graph.Expression :=
  let loc := Host.Input.location (some ⟨44#usize,45#usize⟩)
  ⟨.Read 0#usize,loc,loc⟩

def arena (names : graph.Names) : graph.Graph :=
  { levels := .new _, next_identity := 5#usize, names
    nodes := .from [first,⟨.Boolean false,none,none⟩,last,
      ⟨.Block 3#usize,none,none⟩,⟨.Block 4#usize,none,none⟩,⟨.List 2#usize,none,none⟩]
      (by have := RustM2.room; simp only [List.length_cons,List.length_nil]; omega)
    rows := .from [.new _, .from [1#usize] (by have := RustM2.room; simp; omega),pair 3#usize 4#usize]
      (by have := RustM2.room; simp only [List.length_cons,List.length_nil]; omega)
    links := .new _
    patterns := .from [.new _] (by have := RustM2.room; simp; omega)
    bodies := .from [
      frame 10#usize (.Alias 0#usize true) (.new _),
      frame 11#usize (.User 0#usize true 1#usize) (.new _),
      frame 12#usize (.Alias 2#usize true) (.new _),
      frame 21#usize (.User 0#usize true 0#usize) (pair 0#usize 1#usize),
      frame 22#usize (.User 0#usize true 0#usize) (pair 2#usize 3#usize)]
      (by have := RustM2.room; simp only [List.length_cons,List.length_nil]; omega)
    members := .from [
      ⟨3#usize,0#usize,none,0#usize,true,none⟩,⟨3#usize,1#usize,none,1#usize,true,none⟩,
      ⟨4#usize,0#usize,none,0#usize,true,none⟩,⟨4#usize,1#usize,none,2#usize,true,none⟩]
      (by have := RustM2.room; simp only [List.length_cons,List.length_nil]; omega) }

def keep (id : graph.Instance) : Bool := decide (3 ≤ id.val)

def slots : List admission.aliases.Level := [⟨0#usize,3#usize⟩,⟨0#usize,4#usize⟩]

theorem contexts : Coded slots 0#usize [] ∧ Coded slots 1#usize [3#usize] ∧
    Coded slots 2#usize [4#usize] :=
  ⟨.nil,.cons (j := 0) rfl rfl .nil,.cons (j := 1) rfl rfl .nil⟩

variable (names : graph.Names)

private theorem read {n key : graph.Node} {p : Path} {e : graph.Expression} {next : Place}
    (get : (arena names).nodes.val[n.val]? = some e) (term : e.term = .Read key)
    (lookup : lexical (arena names) key p = some next)
    (boundary : outside (arena names) next.id next.path = next.path) :
    Denotes (arena names) keep p n (some next) := by
  have sp : Spine (arena names) n n [] := .head get (by simp [term])
  have step := Denotes.path (keep := keep) (p := p) sp get
  simpa [term,origin,lookup,follow,boundary] using step

theorem accepts : Breaks (arena names) keep 0#usize [3#usize] (some 0#usize) none := by
  refine Breaks.chain (t := 0#usize) (e := first) (out := none) rfl rfl rfl ?_
  refine Chain.hop (t := 0#usize) (next := some ⟨1#usize,[3#usize]⟩) rfl (by simp) ?_
    (.ends rfl)
  exact read names (e := first) (key := 1#usize) rfl rfl rfl rfl

theorem refuses : Breaks (arena names) keep 0#usize [4#usize] (some 0#usize)
    (some (refuse (.AliasCycle 2#usize) (some ⟨0#usize,⟨44#usize,45#usize⟩⟩))) := by
  refine Breaks.chain (t := 0#usize) (e := first) (out := some 2#usize) rfl rfl rfl ?_
  refine Chain.hop (t := 0#usize) (next := some ⟨2#usize,[4#usize]⟩) rfl (by simp) ?_ ?_
  · exact read names (e := first) (key := 1#usize) rfl rfl rfl rfl
  refine Chain.hop (t := 2#usize) (next := some ⟨0#usize,[4#usize]⟩) rfl ?_ ?_ ?_
  · simp
  · exact read names (e := last) (key := 0#usize) rfl rfl rfl rfl
  exact .back (t := 0#usize) rfl (List.mem_cons_of_mem _ List.mem_cons_self)

end RustM4.HostRules.ContextPair
