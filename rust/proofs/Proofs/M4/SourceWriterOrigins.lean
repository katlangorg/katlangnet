import Proofs.M4.HolderOrigins
import Proofs.M4.ShellRecords
import Proofs.M4.BillDistinct
import Proofs.M4.WiringStep
import Proofs.M4.Frames

/-! A member can be a writer only at a translated assignment
address. The flattened list of assignment cells identifies the
declaring scope, including when two raw scopes have equal contents. -/

namespace RustM4.SourceAdmission.SourceBranches.Placement

open Aeneas.Std katlang_kernel Lowering ParserRoom
open Access.Placement (Holder Writer Authors)
open Configured.Absent

variable {g h : graph.Graph} {d : raw.Document} {unit : graph.Unit}
  {i : Nat} {p q : graph.Instance}

structure Earlier (g h : graph.Graph) : Prop where
  members : Keeps g.members.val h.members.val
  bodies : Keeps g.bodies.val h.bodies.val
  targets : ∀ m ∈ g.members.val, m.body.val < g.bodies.val.length
  arms : ∀ a ∈ g.bodies.val, ∀ b ∈ a.arms.val, b.body.val < g.bodies.val.length
  blocks : ∀ e ∈ g.nodes.val, ∀ i, e.term = .Block i → i.val < g.bodies.val.length

def RawWriter (r : lower.Region) (a : raw.Tree) (i : Nat) (p : graph.Instance) :=
  ∃ (y : raw.Body) (s : raw.Scope) (k : Nat), a.bodies.val[y.val]? = some s ∧
    k ∈ Shells.held s ∧ i = r.bodies.val + k ∧ Edge r.bodies y p

private theorem writer_unique {a : raw.Tree} {r : lower.Region}
    (links : Shells.Links a) (one : RawWriter r a i p) (two : RawWriter r a i q) :
    p = q := by
  obtain ⟨x,_,k,get,mem,eq,left⟩ := one
  obtain ⟨y,_,n,read,hit,another,right⟩ := two
  obtain rfl : k = n := by omega
  have same := Bill.located Shells.held (List.nodup_iff_count_le_one.mp links.unique k)
    get read mem hit
  exact UScalar.eq_of_val_eq (left.trans ((congrArg (r.bodies.val + ·) same).trans right.symm))

def Clear (r : lower.Region) (a : raw.Tree) (h : graph.Graph) :=
  ∀ (x : raw.Body) (j : graph.Instance), Shells.Free a x.val → Edge r.bodies x j →
    ∃ b, h.bodies.val[j.val]? = some b ∧ b.assignment = none

private theorem writer_clear {a : raw.Tree} {r : lower.Region}
    (links : Shells.Links a) (clear : Clear r a h) (writer : RawWriter r a i p) :
    p.val < h.bodies.val.length ∧ ¬Holder h p.val := by
  obtain ⟨y,s,k,read,hit,_,edge⟩ := writer
  have free : Shells.Free a y.val := by
    refine ⟨(List.getElem?_eq_some_iff.mp read).choose,fun mem => ?_⟩
    rw [links.empty y.val mem s read] at hit
    cases hit
  obtain ⟨b,get,blank⟩ := clear y p free edge
  exact ⟨(List.getElem?_eq_some_iff.mp get).choose,by simp [Holder,get,blank]⟩

theorem earlier_body (keep : Keeps g.bodies.val h.bodies.val) (low : i < g.bodies.val.length) :
    i < h.bodies.val.length ∧ (Holder h i ↔ Holder g i) := by
  have get := List.getElem?_eq_getElem low
  have read := keep i _ get
  exact ⟨(List.getElem?_eq_some_iff.mp read).choose,by simp only [Holder,read,get]⟩

def Sources (g h : graph.Graph) (a : raw.Tree) (r : lower.Region) :=
  ∀ (m : graph.Member) p, g.members.val.length ≤ m.val → h.members.val[m.val]? = some p →
    (∃ x : raw.Body, Shells.Free a x.val ∧ Edge r.bodies x p.body) ∨
    (∃ (x y : raw.Body) (s : raw.Scope),
      a.bodies.val[y.val]? = some s ∧ x.val ∈ Shells.held s ∧
      Edge r.bodies x p.body ∧ Edge r.bodies y p.owner) ∨
    g.bodies.val.length + a.bodies.val.length ≤ p.body.val

def Generated (g h : graph.Graph) (a : raw.Tree) :=
  ∀ j, g.bodies.val.length + a.bodies.val.length ≤ j → ¬Holder h j

private theorem writer_source
    (stay : Earlier g h)
    (clear : Clear (baseOf unit g) d.tree h) (later : Generated g h d.tree)
    (sources : Sources g h d.tree (baseOf unit g)) (writer : Writer h i p) :
    (i < g.bodies.val.length ∧ Writer g i p) ∨
      (g.bodies.val.length ≤ i ∧ RawWriter (baseOf unit g) d.tree i p) := by
  obtain ⟨holder,m,mem,rfl,rfl⟩ := writer
  obtain ⟨n,get⟩ := List.mem_iff_getElem?.mp mem
  rcases Nat.lt_or_ge n g.members.val.length with old | new
  · have atN := List.getElem?_eq_getElem old
    have read := stay.members n _ atN
    have hit := atN.trans (read.symm.trans get)
    have inside := List.mem_of_getElem? hit
    have low := stay.targets m inside
    exact .inl ⟨low,(earlier_body stay.bodies low).2.mp holder,m,inside,rfl,rfl⟩
  obtain ⟨j,rfl⟩ := Lowering.address ((List.getElem?_eq_some_iff.mp get).choose.trans_le
    h.members.property)
  rcases sources j m new get with ⟨x,free,edge⟩ | ⟨x,y,s,read,hit,edge,owner⟩ | high
  · obtain ⟨b,read,blank⟩ := clear x m.body free edge
    simp [Holder,read,blank] at holder
  · exact .inr ⟨by rw [edge]; exact Nat.le_add_right _ _,y,s,_,read,hit,edge,owner⟩
  exact (later _ high holder).elim

theorem append_authors (stay : Earlier g h)
    (prior : Authors g) (links : Shells.Links d.tree)
    (clear : Clear (baseOf unit g) d.tree h) (later : Generated g h d.tree)
    (sources : Sources g h d.tree (baseOf unit g)) : Authors h := by
  intro i p writer
  have classify := fun q => writer_source (p := q) (i := i) (d := d) (unit := unit)
    stay clear later sources
  rcases classify p writer with ⟨low,old⟩ | ⟨high,fresh⟩
  · obtain ⟨bound,safe,unique⟩ := prior i p old
    obtain ⟨room,iff⟩ := earlier_body stay.bodies bound
    refine ⟨room,fun hold => safe (iff.mp hold),?_⟩
    intro q other
    rcases classify q other with ⟨_,earlier⟩ | ⟨later',_⟩
    · exact unique q earlier
    omega
  obtain ⟨bound,safe⟩ := writer_clear links clear fresh
  refine ⟨bound,safe,?_⟩
  intro q other
  rcases classify q other with ⟨low,_⟩ | ⟨_,new⟩
  · omega
  exact writer_unique links new fresh

end RustM4.SourceAdmission.SourceBranches.Placement
