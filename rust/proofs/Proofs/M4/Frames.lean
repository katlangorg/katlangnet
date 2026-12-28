import Relations.M4.Frames
import Proofs.M4.Arms
import Proofs.M4.Document

/-! Facts that survive appending more declarations to an already
populated arena. In particular every pattern and every expression in a
preceding unit can be read with its old keys. -/

namespace RustM4.Lowering

open Aeneas.Std katlang_kernel RustM2

variable {a b c : graph.Algorithm} {g h k : graph.Graph} {r : lower.Region}

theorem Keeps.refl {α : Type} (xs : List α) : Keeps xs xs := fun _ _ h => h

theorem Keeps.trans {α : Type} {xs ys zs : List α} (e : Keeps xs ys) (f : Keeps ys zs) :
    Keeps xs zs := fun _ _ h => f _ _ (e _ _ h)

theorem Keeps.append {α : Type} {xs ys : List α} (zs : List α)
    (eq : ys = xs ++ zs) : Keeps xs ys := by
  intro i x read
  rwa [eq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp read).choose]

theorem Retained.refl (a : graph.Algorithm) : Retained a a :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ m => m⟩

theorem Retained.trans (p : Retained a b) (q : Retained b c) : Retained a c :=
  ⟨q.identity.trans p.identity,q.written.trans p.written,q.activation.trans p.activation,
    q.module.trans p.module,q.pending.trans p.pending,q.block.trans p.block,q.opens.trans p.opens,
    q.output.trans p.output,fun _ m => q.properties _ (p.properties _ m)⟩

theorem Retained.shell {first s} (p : Retained a b) (q : Shell r first s a) :
    Shell r first s b := by
  unfold Shell Fields at *
  rw [p.block,p.opens,p.output,p.identity,p.written,p.module,p.activation,p.pending]
  exact q

theorem SameHead.refl (a : graph.Algorithm) : SameHead a a := ⟨rfl,rfl,rfl⟩

theorem SameHead.trans (p : SameHead a b) (q : SameHead b c) : SameHead a c :=
  ⟨q.kind.trans p.kind,q.parameters.trans p.parameters,q.arms.trans p.arms⟩

theorem SameHead.arms_preserved {group id} (p : SameHead a b) (q : Arms r group id a) :
    Arms r group id b := by
  unfold Arms
  rw [p.kind,p.parameters,p.arms]
  exact q

theorem Retains.refl (g : graph.Graph) : Retains g g :=
  ⟨Words.Embeds.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,Keeps.refl _,
    le_rfl,fun _ _ read => ⟨_,read,Retained.refl _⟩⟩

theorem Retains.trans (p : Retains g h) (q : Retains h k) : Retains g k := by
  refine ⟨p.words.trans q.words,p.nodes.trans q.nodes,p.rows.trans q.rows,p.links.trans q.links,
    p.patterns.trans q.patterns,p.members.trans q.members,p.length.trans q.length,?_⟩
  intro i a read
  obtain ⟨b,seen,old⟩ := p.bodies i a read
  obtain ⟨c,last,after⟩ := q.bodies i b seen
  exact ⟨c,last,old.trans after⟩

theorem address {i : Nat} (bound : i < Usize.max) : ∃ j : graph.Instance, j.val = i :=
  ⟨Usize.ofNatCore i (by simp [Usize.max,Usize.numBits] at bound ⊢;omega),rfl⟩

theorem Retains.atNat (e : Retains g h) {i : Nat} (read : g.bodies.val[i]? = some a) :
    ∃ b, h.bodies.val[i]? = some b ∧ Retained a b := by
  obtain ⟨j,rfl⟩ := address ((List.getElem?_eq_some_iff.mp read).choose.trans_le g.bodies.property)
  exact e.bodies _ _ read

theorem Retains.property (e : Retains g h) {m p} (prev : Property g m p) : Property h m p := by
  obtain ⟨stored,_,atOwner,mem⟩ := prev
  obtain ⟨_,get,keep⟩ := e.bodies _ _ atOwner
  exact ⟨e.members _ _ stored,_,get,keep.properties _ mem⟩

theorem Retains.shells (p : Retains g h) {first tree} (q : Bodies r first tree g) :
    Bodies r first tree h := by
  intro i s read
  obtain ⟨a,atBody,fields⟩ := q _ _ read
  obtain ⟨b,found,keep⟩ := p.atNat atBody
  exact ⟨b,found,keep.shell fields⟩

theorem Retains.tables (p : Retains g h) {t d} (q : Rebased r t d g) : Rebased r t d h := by
  constructor
  · intro i x get
    obtain ⟨y,read,rel⟩ := q.nodes i x get
    exact ⟨y,p.nodes _ _ read,rel.later p.words⟩
  · intro i x get
    obtain ⟨y,read,rel⟩ := q.rows i x get
    exact ⟨y,p.rows _ _ read,rel⟩
  · intro i x get
    obtain ⟨y,read,rel⟩ := q.links i x get
    exact ⟨y,p.links _ _ read,rel⟩
  · intro i x get
    obtain ⟨j,y,key,read,rel⟩ := q.heads i x get
    exact ⟨j,y,key,p.patterns _ _ read,rel.later p.words⟩

theorem Unchanged.refl (g : graph.Graph) : Unchanged g g [] :=
  fun _ _ read _ => ⟨_,read,SameHead.refl _⟩

theorem Unchanged.trans {xs ys} (p : Unchanged g h xs) (q : Unchanged h k ys) :
    Unchanged g k (xs ++ ys) := by
  intro i a read ne
  simp only [List.mem_append,not_or] at ne
  obtain ⟨b,seen,old⟩ := p i a read ne.1
  obtain ⟨c,last,after⟩ := q i b seen ne.2
  exact ⟨c,last,old.trans after⟩

theorem Unchanged.marked {xs group} (p : Unchanged g h xs) (before : Marked r g group)
    (free : ∀ i ∈ targets r group.branches.val, i ∉ xs) : Marked r h group := by
  intro kind i member
  obtain ⟨a,read,branch⟩ := before kind i member
  obtain ⟨j,rfl⟩ := address ((List.getElem?_eq_some_iff.mp read).choose.trans_le g.bodies.property)
  obtain ⟨b,found,keep⟩ := p j a read (free _ member)
  exact ⟨b,found,keep.kind.trans branch⟩

theorem Family.later {t owner group head xs} (p : Family r t g owner group head)
    (grow : Retains g h) (same : Unchanged g h xs)
    (free : ∀ i ∈ targets r group.branches.val, i ∉ xs)
    (owners : ∀ (id : graph.Instance) a, g.bodies.val[id.val]? = some a →
      Arms r group id a → id.val ∉ xs) :
    Family r t h owner group head := by
  obtain ⟨m,n,id,a,member,spell,read,arms,marked⟩ := p
  obtain ⟨b,get,eq⟩ := same id a read (owners id a read arms)
  exact ⟨m,n,id,b,grow.property member,grow.words _ _ spell,get,eq.arms_preserved arms,
    same.marked marked free⟩

end RustM4.Lowering
