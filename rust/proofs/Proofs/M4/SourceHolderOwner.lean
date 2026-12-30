import Proofs.M4.SourceHolderRun

/-! A member must have an owner visited as an ordinary body.
A module tag can change the stored owner itself. It changes neither
the address of that owner nor the children visited from its record. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage SourceImage.Imported SourceImage.Discovery

def SeenMember (g : graph.Graph) (root : graph.Instance) (m : graph.Member) :=
  ∃ i : graph.Instance, ∃ a, Needed g root (.body i) ∧ g.bodies.val[i.val]? = some a ∧
    a.kind ≠ .Family ∧ m ∈ a.properties.val

variable {g h : graph.Graph} {root id : graph.Instance} {m : graph.Member}
  {unit : Option graph.Unit} {j : Job}

private theorem map_path (same : ∀ r, Written g r → Written h r)
    (visit : Needed g root j) : Needed h root j := by
  induction visit with
  | start => exact .start
  | next item _ child ih => exact .next (same _ item) ih child

theorem SeenMember.later (seen : SeenMember g root m)
    (stay : Preserved g h) (safe : Configured.Absent.Readable g) : SeenMember h root m := by
  obtain ⟨i,a,path,read,kind,mem⟩ := seen
  exact ⟨i,a,map_path (fun _ x => x.kept stay safe) path,stay.2.2.1 _ _ read,kind,mem⟩

private def SameOwner (g h : graph.Graph) :=
  ∀ (i : graph.Instance) a, g.bodies.val[i.val]? = some a →
    ∃ b, h.bodies.val[i.val]? = some b ∧ b.kind = a.kind ∧
      b.properties = a.properties ∧ contents h b = contents g a

private theorem owners (mark : Marked g h id unit) : SameOwner g h ∧ SameOwner h g := by
  obtain ⟨a,bs,read,rfl,write⟩ := mark
  have inside := (List.getElem?_eq_some_iff.mp read).choose
  constructor
  · intro i x old
    by_cases same : id.val = i.val
    · rw [← same,read] at old
      cases Option.some.inj old
      simp only [write,← same,List.getElem?_set_self inside]
      cases unit <;> exact ⟨_,rfl,rfl,rfl,rfl⟩
    simp only [write,List.getElem?_set_ne same]
    exact ⟨x,old,rfl,rfl,rfl⟩
  intro i x now
  change bs.val[i.val]? = some x at now
  rw [write] at now
  by_cases same : id.val = i.val
  · rw [← same,List.getElem?_set_self inside] at now
    cases Option.some.inj now
    rw [← same]
    cases unit <;> exact ⟨a,read,rfl,rfl,rfl⟩
  rw [List.getElem?_set_ne same] at now
  exact ⟨x,now,rfl,rfl,rfl⟩

private theorem carry (matchBody : SameOwner g h) (nodes : g.nodes = h.nodes)
    (order : Ownership.children g = Ownership.children h) :
    ∀ x, Written g x → Written h x := by
  intro x item
  cases item with
  | @body i a read =>
    obtain ⟨b,get,_,_,same⟩ := matchBody i a read
    rw [← same]
    exact .body get
  | row read below =>
    rw [nodes] at read
    rw [order] at below
    exact .row read below

private theorem records (mark : Marked g h id unit) :
    ∀ x, Written g x ↔ Written h x := by
  obtain ⟨forward,back⟩ := owners mark
  obtain ⟨a,bs,_,rfl,_⟩ := mark
  have order : Ownership.children g = Ownership.children {g with bodies := bs} := by
    funext t
    cases t
    case Dot _ _ _ args _ => cases args <;> rfl
    all_goals rfl
  exact fun x => ⟨carry forward rfl order x,carry back rfl order.symm x⟩

theorem seen_before_tag (mark : Marked g h id unit) (visit : Needed h root j) :
    Needed g root j :=
  map_path (fun x => (records mark x).mpr) visit

theorem SeenMember.mark (seen : SeenMember g root m) (edit : Marked g h id unit) :
    SeenMember h root m := by
  obtain ⟨i,a,path,read,kind,mem⟩ := seen
  obtain ⟨b,get,eq,props,_⟩ := (owners edit).1 i a read
  exact ⟨i,b,map_path (fun x => (records edit x).mp) path,get,eq ▸ kind,props ▸ mem⟩

end RustM4.SourceAdmission.SourceBranches
