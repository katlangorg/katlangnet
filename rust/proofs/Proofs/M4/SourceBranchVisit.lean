import Proofs.M4.SourceDiscoveryArms
import Proofs.M4.FlagWrites
import Proofs.M4.Visit

/-! A discovered waiting site comes from a physical arm. Transfer its
classification to the queued visit. Delaying the first load writes the
pending flag. Delaying further loads in the same arm writes nothing. -/

namespace RustM4.SourceAdmission.SourceBranches

open Aeneas.Std katlang_kernel SourceImage

def Branch (g : graph.Graph) (i : graph.Instance) : Prop :=
  ∀ b, g.bodies.val[i.val]? = some b → b.kind = .Branch

def Waiting (g : graph.Graph) : Prop :=
  ∀ (i : graph.Instance) b, g.bodies.val[i.val]? = some b → b.pending = true → b.kind = .Branch

def Arms (g : graph.Graph) : Prop :=
  ∀ a ∈ g.bodies.val, ∀ arm ∈ a.arms.val, Branch g arm.body

def FamilyArms (g : graph.Graph) : Prop :=
  ∀ a ∈ g.bodies.val, a.kind = .Family → ∀ arm ∈ a.arms.val, Branch g arm.body

def Classified (g : graph.Graph) (x : modules.discover.Load) : Prop :=
  ∀ w, x.branch = some w → Branch g w.body

variable {g h : graph.Graph} {x : modules.discover.Load}

theorem discovered_family {key start xs} (arms : FamilyArms g)
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, Classified g x := by
  intro site mem w tag
  obtain ⟨a,found,kind,arm,hit,eq⟩ := source_discovery_family scan site mem w tag
  rw [← eq]
  exact arms a found kind arm hit

theorem discovered {key start xs} (arms : Arms g)
    (scan : modules.discover.sites g key start = .ok xs) :
    ∀ x ∈ xs.val, Classified g x :=
  discovered_family (fun a mem _ => arms a mem) scan

private theorem written {i} (edit : Marked g h i none) :
    (∀ j, Branch g j → Branch h j) ∧ (Waiting g → Branch g i → Waiting h) := by
  obtain ⟨a,_,get,rfl,store⟩ := edit
  have low := (List.getElem?_eq_some_iff.mp get).choose
  constructor
  · intro j prior b read
    simp only [store] at read
    by_cases same : i.val = j.val
    · cases UScalar.eq_of_val_eq same
      simp [low] at read
      subst b
      exact prior a get
    rw [List.getElem?_set_ne same] at read
    exact prior b read
  intro prior branch j b read wait
  simp only [store] at read
  by_cases same : i.val = j.val
  · cases UScalar.eq_of_val_eq same
    simp [low] at read
    subst b
    exact branch a get
  rw [List.getElem?_set_ne same] at read
  exact prior j b read wait

private theorem flagged {ps} (steps : Flags g ps h) (prior : Waiting g)
    (branch : ∀ p ∈ ps, Branch g p.body) :
    Waiting h ∧ ∀ j, Branch g j → Branch h j := by
  induction steps with
  | none => exact ⟨prior,fun _ h => h⟩
  | next edit _ ih =>
    obtain ⟨keep,delay⟩ := written edit
    obtain ⟨after,preserve⟩ := ih (delay prior (branch _ (List.mem_cons_self ..)))
      (fun p mem => keep _ (branch _ (List.mem_cons_of_mem _ mem)))
    exact ⟨after,fun j base => preserve j (keep j base)⟩

theorem delayed {l n inputs c k m w} (prior : Waiting g)
    (site : Classified g x) (tag : x.branch = some w)
    (visit : modules.acquire.Loader.visit l g n inputs c x = .ok (k,h,m)) :
    Waiting h ∧ ∀ y, Classified g y → Classified h y := by
  obtain ⟨_,_,steps,names⟩ := flag_write (Loading.postponed tag visit)
  obtain ⟨after,keep⟩ := flagged steps prior (fun p mem => by
    rw [names p mem]
    exact site w tag)
  exact ⟨after,fun _ base a flag => keep _ (base a flag)⟩

end RustM4.SourceAdmission.SourceBranches
