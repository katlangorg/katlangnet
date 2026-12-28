import Proofs.M4.CoreHeads
import Proofs.M4.Letters
import Proofs.M4.TreeStage

/-! One place of the graph has one canonical form. So a shared part looks
the same wherever the tree repeats it. The form does not depend on the
function that gives the names, because a stored name has one text. -/

namespace RustM4.HostTree

open Aeneas.Std katlang_kernel

variable {g : graph.Graph} {acc : List host.Access} {word word' : graph.Name → String}

theorem unary_one {k : lexer.Kind} {a b : KatLang.UnaryOp} (h : CoreView.Unary k a)
    (h' : CoreView.Unary k b) : a = b := by
  cases h <;> cases h' <;> rfl

theorem binary_one {k : lexer.Kind} {a b : KatLang.BinaryOp} (h : CoreView.Binary k a)
    (h' : CoreView.Binary k b) : a = b := by
  cases h <;> cases h' <;> rfl

theorem compare_one {k : lexer.Kind} {a b : KatLang.ComparisonOp} (h : CoreView.Compare k a)
    (h' : CoreView.Compare k b) : a = b := by
  cases h <;> cases h' <;> rfl

theorem parameters_one {xs : List graph.Pattern} {ys zs : List KatLang.ParameterPattern}
    (h : Parameters g word xs ys) : Parameters g word' xs zs → ys = zs := by
  induction h generalizing zs with
  | nil => intro h'; cases h'; rfl
  | capture kind _ named _ ih =>
    intro h'
    cases h' with
    | capture kind' _ named' rest =>
      rw [kind] at kind'
      cases kind'
      rw [worded_one named named',ih rest]
    | sequence kind' | list kind' | unpacking kind' => rw [kind] at kind'; cases kind'
  | sequence kind get _ _ one ih =>
    intro h'
    cases h' with
    | sequence kind' get' items rest =>
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [one items,ih rest]
    | capture kind' | list kind' | unpacking kind' => rw [kind] at kind'; cases kind'
  | list kind get _ _ one ih =>
    intro h'
    cases h' with
    | list kind' get' items rest =>
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [one items,ih rest]
    | capture kind' | sequence kind' | unpacking kind' => rw [kind] at kind'; cases kind'
  | unpacking kind get _ _ one ih =>
    intro h'
    cases h' with
    | unpacking kind' get' items rest =>
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [one items,ih rest]
    | capture kind' | sequence kind' | list kind' => rw [kind] at kind'; cases kind'

theorem arguments_one {xs : List graph.Pattern} {ys zs : List KatLang.Pattern}
    (h : Arguments g word xs ys) : Arguments g word' xs zs → ys = zs := by
  induction h generalizing zs with
  | nil => intro h'; cases h'; rfl
  | @bind p b c _ _ kind _ mode named _ ih =>
    intro h'
    cases h' with
    | @bind _ b' c' _ _ kind' _ mode' named' rest =>
      rw [kind] at kind'
      cases kind'
      rw [mode] at mode'
      have : c = c' := by cases c <;> cases c' <;> first | rfl | cases mode'
      rw [this,worded_one named named',ih rest]
    | integer kind' | string kind' | bool kind' | sequence kind' | list kind' =>
      rw [kind] at kind'
      cases kind'
  | integer kind number _ ih =>
    intro h'
    cases h' with
    | integer kind' number' rest =>
      rw [kind] at kind'
      cases kind'
      rw [Heads.Integer.unique number number',ih rest]
    | bind kind' | string kind' | bool kind' | sequence kind' | list kind' =>
      rw [kind] at kind'
      cases kind'
  | string kind named _ ih =>
    intro h'
    cases h' with
    | string kind' named' rest =>
      rw [kind] at kind'
      cases kind'
      rw [worded_one named named',ih rest]
    | bind kind' | integer kind' | bool kind' | sequence kind' | list kind' =>
      rw [kind] at kind'
      cases kind'
  | bool kind _ ih =>
    intro h'
    cases h' with
    | bool kind' rest =>
      rw [kind] at kind'
      cases kind'
      rw [ih rest]
    | bind kind' | integer kind' | string kind' | sequence kind' | list kind' =>
      rw [kind] at kind'
      cases kind'
  | sequence kind get _ _ one ih =>
    intro h'
    cases h' with
    | sequence kind' get' items rest =>
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [one items,ih rest]
    | bind kind' | integer kind' | string kind' | bool kind' | list kind' =>
      rw [kind] at kind'
      cases kind'
  | list kind get _ _ one ih =>
    intro h'
    cases h' with
    | list kind' get' items rest =>
      rw [kind] at kind'
      cases kind'
      rw [get] at get'
      cases get'
      rw [one items,ih rest]
    | bind kind' | integer kind' | string kind' | bool kind' | sequence kind' =>
      rw [kind] at kind'
      cases kind'

theorem named_one {xs : List graph.Pattern} {ys zs : List KatLang.Ident}
    (h : Named g word xs ys) : Named g word' xs zs → ys = zs := by
  induction h generalizing zs with
  | nil => intro h'; cases h'; rfl
  | cons kind _ _ named _ ih =>
    intro h'
    cases h' with
    | cons kind' _ _ named' rest =>
      rw [kind] at kind'
      cases kind'
      rw [worded_one named named',ih rest]

theorem property_one {m : graph.Member} {p : graph.Property} {x : Option host.Access} {a : KatLang.Algorithm}
    (named : Worded g word p.name) (named' : Worded g word' p.name) (known : Known g word x)
    (known' : Known g word' x) : property word m p x a = property word' m p x a := by
  have shown : exposure word x = exposure word' x := by
    cases x with
    | none => rfl
    | some x =>
      cases x with
      | Exported | Conditional => rfl
      | Captured ns rs =>
        rw [exposure,exposure]
        exact congrArg _ (List.map_congr_left fun n mem => worded_one (known.1 n mem) (known'.1 n mem))
  have deep : depths word x = depths word' x := by
    cases x with
    | none => rfl
    | some x =>
      cases x with
      | Exported | Conditional => rfl
      | Captured ns rs =>
        cases rs with
        | none => rfl
        | some v =>
          rw [depths,depths]
          exact congrArg some (List.map_congr_left fun r mem => by
            rw [worded_one (known.2 v rfl r mem) (known'.2 v rfl r mem)])
  rw [property,property,worded_one named named',shown,deep]

theorem Whole.one {i : graph.Instance} {a b : graph.Algorithm} (h : Whole g i a) (h' : Whole g i b) :
    a = b := by
  have := h.stored
  rw [h'.stored] at this
  exact (Option.some.inj this).symm

theorem view_one {k : Key} {x y : Data} (h : View g acc word k x) : View g acc word' k y → x = y := by
  induction h generalizing y with
  | node get _ ih =>
    intro h'
    cases h' with
    | node get' view =>
      rw [get] at get'
      cases get'
      cases ih view
      rfl
  | number n => intro h'; cases h' with | number n' => rw [Heads.Integer.unique n n']
  | text n => intro h'; cases h' with | text n' => rw [worded_one n n']
  | read n => intro h'; cases h' with | read n' => rw [worded_one n n']
  | parameter n => intro h'; cases h' with | parameter n' => rw [worded_one n n']
  | bool | empty | absent | nil | links_nil | members_nil | arms_nil | root =>
    intro h'; cases h'; rfl
  | block _ ih => intro h'; cases h' with | block v => cases ih v; rfl
  | capture _ ih => intro h'; cases h' with | capture v => cases ih v; rfl
  | list _ ih => intro h'; cases h' with | list v => cases ih v; rfl
  | call _ _ one two => intro h'; cases h' with | call v w => cases one v; cases two w; rfl
  | dot n _ _ _ one two three =>
    intro h'
    cases h' with
    | dot n' u v w => cases one u; cases two v; cases three w; rw [worded_one n n']
  | project _ _ one two => intro h'; cases h' with | project v w => cases one v; cases two w; rfl
  | spread _ ih => intro h'; cases h' with | spread v => cases ih v; rfl
  | unary op _ ih =>
    intro h'
    cases h' with
    | unary op' v => cases ih v; rw [unary_one op op']
  | binary op _ _ one two =>
    intro h'
    cases h' with
    | binary op' v w => cases one v; cases two w; rw [binary_one op op']
  | comparison _ _ one two =>
    intro h'
    cases h' with
    | comparison v w => cases one v; cases two w; rfl
  | present _ ih => intro h'; cases h' with | present v => cases ih v; rfl
  | bundle get _ ih =>
    intro h'
    cases h' with
    | bundle get' view =>
      rw [get] at get'
      cases get'
      exact ih view
  | cons _ _ one two => intro h'; cases h' with | cons v w => cases one v; cases two w; rfl
  | chain get _ ih =>
    intro h'
    cases h' with
    | chain get' view =>
      rw [get] at get'
      cases get'
      exact ih view
  | links_cons op _ _ one two =>
    intro h'
    cases h' with
    | links_cons op' v w => cases one v; cases two w; rw [compare_one op op']
  | ordinary whole kind get params _ _ _ _ one two three four =>
    intro h'
    cases h' with
    | ordinary whole' kind' get' params' u v w x =>
      cases whole.one whole'
      rw [get] at get'
      cases get'
      cases parameters_one params params'
      cases one u
      cases two v
      cases three w
      cases four x
      rfl
    | family whole' kind' | «alias» whole' kind' | native whole' kind' =>
      cases whole.one whole'
      rw [kind'] at kind
      cases kind
  | family whole kind _ _ _ _ _ one two three =>
    intro h'
    cases h' with
    | family whole' kind' _ _ u v w =>
      cases whole.one whole'
      cases one u
      cases two v
      cases three w
      rfl
    | ordinary whole' kind' =>
      cases whole.one whole'
      rw [kind] at kind'
      cases kind'
    | «alias» whole' kind' | native whole' kind' =>
      cases whole.one whole'
      rw [kind] at kind'
      cases kind'
  | «alias» whole kind _ _ _ _ one two three four =>
    intro h'
    cases h' with
    | «alias» whole' kind' u v w x =>
      cases whole.one whole'
      rw [kind] at kind'
      cases kind'
      cases one u
      cases two v
      cases three w
      cases four x
      rfl
    | ordinary whole' kind' | family whole' kind' | native whole' kind' =>
      cases whole.one whole'
      rw [kind] at kind'
      cases kind'
  | native whole kind _ _ _ _ _ which =>
    intro h'
    cases h' with
    | native whole' kind' _ _ _ _ _ which' =>
      cases whole.one whole'
      rw [which] at which'
      cases which'
      rfl
    | ordinary whole' kind' | family whole' kind' | «alias» whole' kind' =>
      cases whole.one whole'
      rw [kind] at kind'
      cases kind'
  | members_cons get named known _ _ one two =>
    intro h'
    cases h' with
    | members_cons get' named' known' v w =>
      rw [get] at get'
      cases get'
      cases one v
      cases two w
      rw [property_one named named' known known']
  | arms_cons get args _ _ one two =>
    intro h'
    cases h' with
    | arms_cons get' args' v w =>
      rw [get] at get'
      cases get'
      cases arguments_one args args'
      cases one v
      cases two w
      rfl
  | level get _ _ whole _ gets named _ _ _ _ one two three =>
    intro h'
    cases h' with
    | level get' _ _ whole' _ gets' named' _ u v w =>
      rw [get] at get'
      cases get'
      cases whole.one whole'
      rw [gets] at gets'
      cases gets'
      cases named_one named named'
      cases one u
      cases two v
      cases three w
      rfl

/-- A submission stands for one canonical program. -/
theorem program_one {e : host.Entry} {x y : Admit.Stage} (h : Program g acc word e x)
    (h' : Program g acc word' e y) : x = y := by
  cases h with
  | expression view =>
    cases h' with
    | expression view' => cases view_one view view'; rfl
  | algorithm view =>
    cases h' with
    | algorithm view' => cases view_one view view'; rfl

end RustM4.HostTree
