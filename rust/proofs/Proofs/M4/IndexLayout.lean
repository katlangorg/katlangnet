import Relations.M4.IndexLayout
import Proofs.M4.Index

namespace RustM4.Ownership

open katlang_kernel

variable {α : Type} {t : scope.Index α}

theorem IndexLayout.aligned (ok : IndexLayout t) : Aligned t :=
  ⟨⟨fun r mem => ⟨ok.bound r mem,ok.sorted r mem⟩,ok.covers,ok.count,ok.levels,ok.unique⟩,ok.size⟩

theorem Aligned.layout (ok : Aligned t) : IndexLayout t :=
  ⟨fun r mem => (ok.keys.sound r mem).valid,fun r mem => (ok.keys.sound r mem).order,
   ok.keys.all,ok.keys.count,ok.keys.levels,ok.keys.unique,ok.size⟩

end RustM4.Ownership
