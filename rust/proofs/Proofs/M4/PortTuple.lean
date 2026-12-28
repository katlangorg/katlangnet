import Proofs.M4.PortPaths

/-! Several calls in a refused open pass the reader back in a tuple.
Track its position through those tuples, including the case where
the route and the binding both change. -/

namespace RustM4.Access.Ports

open Aeneas.Std katlang_kernel Root

abbrev Point := graph.Instance × Slot
abbrev Sent (g : graph.Graph) (k : Slot) (x : Flow) {α : Type} [Carries α]
    (loc : α → Slot) (r : Result α) :=
  Returns (fun p => Safe g x → Inside x k →
    Progress g x (Carries.flow p) ∧ Inside (Carries.flow p) (loc p)) r

variable {g : graph.Graph} {k : Slot} {x : Flow} {α β γ : Type} [Carries β] {loc : β → Slot}

theorem sent {y : β} (ports : (Carries.flow y).sets = x.sets)
    (levels : (Carries.flow y).levels = x.levels)
    (places : (Carries.flow y).places = x.places) (key : loc y = k) :
    Sent g k x loc (.ok y) := by
  intro p h s v
  cases Result.ok_injective h
  have move := same s ports levels places
  exact ⟨move,key.symm ▸ move.keep v⟩

theorem plain {r : Result Flow} (read : Checks g k x r) :
    Sent g k x (fun _ => k) r := by
  intro y h s v
  have move := read y h s v
  exact ⟨move,move.keep v⟩

theorem skipped {m : Result α} {f : α → Result β}
    (tail : ∀ a, Sent g k x loc (f a)) : Sent g k x loc (Aeneas.Std.bind m f) := by
  intro z call
  obtain ⟨a,_,step⟩ := returned call
  exact tail a z step

theorem deliver [Carries α] {m : Result α} {f : α → Result β}
    (whereAt : α → Slot) (first : Sent g k x whereAt m)
    (tail : ∀ a, Sent g (whereAt a) (Carries.flow a) loc (f a)) :
    Sent g k x loc (Aeneas.Std.bind m f) := by
  intro z h s v
  obtain ⟨a,made,next⟩ := returned h
  obtain ⟨step,bound⟩ := first a made s v
  obtain ⟨result,known⟩ := tail a z next step.safe bound
  exact ⟨step.thenDo result,known⟩

theorem point {m : Result (Flow × Point × γ)} {f : Flow × Point × γ → Result β}
    (first : Sent g k x (fun t => t.2.1.2) m)
    (tail : ∀ y i j u, Sent g j y loc (f (y,(i,j),u))) :
    Sent g k x loc (Aeneas.Std.bind m f) :=
  deliver _ first (fun ⟨y,⟨i,j⟩,u⟩ => tail y i j u)

theorem direct {m : Result (Flow × Point)} {f : Flow × Point → Result β}
    (first : Sent g k x (fun t => t.2.2) m)
    (tail : ∀ y i j, Sent g j y loc (f (y,i,j))) :
    Sent g k x loc (Aeneas.Std.bind m f) :=
  deliver _ first (fun ⟨y,i,j⟩ => tail y i j)

theorem pairedStep {m : Result (Flow × γ)} {f : Flow × γ → Result β}
    (first : Sent g k x (fun _ => k) m)
    (tail : ∀ y u, Sent g k y loc (f (y,u))) :
    Sent g k x loc (Aeneas.Std.bind m f) :=
  deliver _ first (fun ⟨y,u⟩ => tail y u)

theorem single {m : Result Flow} {f : Flow → Result β}
    (first : Checks g k x m) (tail : ∀ y, Sent g k y loc (f y)) :
    Sent g k x loc (Aeneas.Std.bind m f) :=
  deliver _ (plain first) tail

theorem atEnd {m : Result (Flow × Point × γ)} {f : Flow × Point × γ → Result Flow}
    (first : Sent g k x (fun t => t.2.1.2) m)
    (tail : ∀ y i j u, Checks g j y (f (y,(i,j),u))) :
    Checks g k x (Aeneas.Std.bind m f) := by
  intro z h s v
  obtain ⟨⟨y,⟨i,j⟩,u⟩,made,next⟩ := returned h
  obtain ⟨step,bound⟩ := first _ made s v
  exact step.thenDo (tail y i j u z next step.safe bound)

scoped macro "site_step" : tactic => `(tactic|
  first
  | exact sent rfl rfl rfl rfl
  | (apply point; rotate_left; intro; intro; intro; intro)
  | (apply direct; rotate_left; intro; intro; intro)
  | (apply pairedStep; rotate_left; intro; intro)
  | (apply single; rotate_left; intro)
  | (apply skipped; port_arg)
  | split
  | simp only [uncurry_apply_pair,Function.uncurry_apply_pair])

end RustM4.Access.Ports
