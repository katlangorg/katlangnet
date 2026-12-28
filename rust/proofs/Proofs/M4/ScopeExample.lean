import Proofs.M4.LeafWalk

/-! A complete entry of a binding and an occurrence under two native
levels. The name catalog is immaterial to the scope pass, which sees
only handles. -/

namespace RustM4.Ownership.Sample

open Aeneas.Std katlang_kernel

def p : prelude.Prelude := ⟨0#usize,1#usize,0#usize,1#usize,2#usize,3#usize,4#usize⟩

def alg (i ps rows : Usize) : graph.Algorithm :=
  ⟨i,i,none,false,none,.Inferred,false,ps,0#usize,alloc.vec.Vec.new _,rows,alloc.vec.Vec.new _,none⟩

def outer := alg 0#usize 0#usize 0#usize
def math := alg 1#usize 0#usize 0#usize
def root := alg 2#usize 1#usize 1#usize

def cap : graph.Capture := ⟨.New,none,0#usize,.Normal,none,false,0#usize⟩
def param : graph.Pattern := ⟨.Bind cap,none,none⟩
def expr : graph.Expression := ⟨.Read 0#usize,none,none⟩

def graphOf (names : graph.Names) : graph.Graph :=
  ⟨alloc.vec.Vec.new _,3#usize,names,alloc.vec.Vec.from [expr] (by simp;have := RustM2.room;omega),
    alloc.vec.Vec.from [alloc.vec.Vec.new _,alloc.vec.Vec.from [0#usize]
      (by simp;have := RustM2.room;omega)] (by simp;have := RustM2.room;omega),
    alloc.vec.Vec.new _,
    alloc.vec.Vec.from [alloc.vec.Vec.new _,alloc.vec.Vec.from [param]
      (by simp;have := RustM2.room;omega)] (by simp;have := RustM2.room;omega),
    alloc.vec.Vec.from [outer,math,root] (by simp;have := RustM2.room;omega),
    alloc.vec.Vec.new _⟩

theorem prepared (names : graph.Names) : Outer (graphOf names) p outer math := by
  refine ⟨by decide,⟨alloc.vec.Vec.new _,rfl,.empty⟩,?_,?_,?_⟩
  · exact ⟨rfl,⟨alloc.vec.Vec.new _,rfl,rfl⟩,[],.nil,rfl⟩
  · exact ⟨rfl,⟨alloc.vec.Vec.new _,rfl,rfl⟩,[],.nil,rfl⟩
  · exact Nat.zero_le _

theorem simple (names : graph.Names) : Leaf (graphOf names) p 2#usize root 0#usize expr := by
  refine ⟨rfl,by decide,by decide,rfl,?_,rfl,⟨alloc.vec.Vec.new _,rfl,rfl⟩,?_,rfl,rfl,rfl⟩
  · have one : Patterns.Expansion (graphOf names) [param] [param] :=
      .node (children := []) (below := []) (rest := []) rfl .empty .empty
    exact ⟨[param],⟨alloc.vec.Vec.from [param] (by simp;have := RustM2.room;omega),
      rfl,by simpa using one⟩,by simp;have := RustM2.room;omega⟩
  · exact ⟨alloc.vec.Vec.from [0#usize] (by simp;have := RustM2.room;omega),rfl,rfl⟩

theorem constructed (names : graph.Names) :
    ∃ t, scope.build (graphOf names) p (some 2#usize) = .ok t ∧
      t.levels.val.length = 3 ∧ Directory (graphOf names) t ∧
      ∃ s, Prefix (graphOf names) p s (firstTask p 2#usize root) t [] := by
  have data := prepared names
  have input := simple names
  have off : ∀ a ∈ (graphOf names).bodies.val, a.pending = false := by
    change ∀ a ∈ [outer,math,root], a.pending = false
    simp [outer,math,root,alg]
  obtain ⟨s,t,_,run,_,_,events,_,_,dir,size,_⟩ :=
    construct_scopes data input.read (input.bounded data) off
  exact ⟨t,run,size,dir,s,events⟩

end RustM4.Ownership.Sample
