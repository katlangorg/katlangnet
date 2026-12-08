#!/usr/bin/perl
# Supply-visit study (8 December 2026, README.md here). Instruments the scratch copy of lean/KatLang.lean that
# reproduce.sh exports (argument: the file), never the repository's. Observation only: each traced definition
# returns its production value. Lines on stderr: SVP V (a resolveAliasChase visit), SVP S (supplyNeed allocating an
# expression cell), SVP F (evalSuppliedAt: the first VALUE demand of a supplied expression cell).
use strict;
use warnings;

my $path = shift or die "usage: patch-lean.pl <KatLang.lean>";
open my $in, '<:raw', $path or die "$path: $!";
local $/;
my $t = <$in>;
close $in;

sub rep {
    my ($old, $new, $what) = @_;
    my $count = () = $t =~ /\Q$old\E/g;
    die "$what: expected 1 match, found $count\n" unless $count == 1;
    my $i = index($t, $old);
    substr($t, $i, length($old)) = $new;
}

rep(q^def supplyNeed (source : Expr) (caller : EvalCtx) (values : ValEnv) : EvalM Nat := do^,
q^/-! Supply-visit study (scratch instrumentation only). -/
partial def svpShow : Expr -> String
  | .resolve n => n
  | .param n => "param " ++ n
  | .dotMember t n _ none => svpShow t ++ "." ++ n
  | .dotMember t n _ (some _) => svpShow t ++ "." ++ n ++ "(...)"
  | .call f _ => svpShow f ++ "(...)"
  | .algorithmExpr _ => "{...}"
  | _ => "expr"

def svpSupply (source : Expr) : Expr :=
  dbgTrace ("SVP\tS\t" ++ svpShow source) fun _ => source

def supplyNeed (source : Expr) (caller : EvalCtx) (values : ValEnv) : EvalM Nat := do^, 'supply def');
rep(q^  allocateNeed (.expression source caller values)

/-- The address of the cell parameter `name` holds^,
q^  allocateNeed (.expression (svpSupply source) caller values)

/-- The address of the cell parameter `name` holds^, 'supply body');
rep(q^/-- The RECORDED binding cell of a non-parameter row^,
q^def svpVisit (a : Algorithm) (visited : List AliasChaseKey) (key : AliasChaseKey) : AliasChaseKey :=
  let first := if visited.contains key then "0" else "1"
  let own := match aliasOwnProperty? a with
    | some p => p.name
    | none => "-"
  let target := match a with
    | .alias _ _ _ t _ r => (if r then "ref->" else "carrier->") ++ svpShow t
    | _ => "?"
  dbgTrace ("SVP\tV\t" ++ own ++ "\t" ++ target ++ "\tfirst=" ++ first) fun _ => key

def svpForce (address : Nat) (e : Expr) : Expr :=
  dbgTrace ("SVP\tF\t" ++ toString address ++ "\t" ++ svpShow e) fun _ => e

/-- The RECORDED binding cell of a non-parameter row^, 'helpers');
rep(q^        let key := aliasChaseKey a
^, q^        let key := svpVisit a visited (aliasChaseKey a)
^, 'visit');
rep(q^  def EvalBody.evalSuppliedAt (rec : EvalRec) (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
    match linkEdge? e with^,
q^  def EvalBody.evalSuppliedAt (rec : EvalRec) (address : Nat) (e : Expr) (ctx : EvalCtx) (env : ValEnv) : EvalM CountedResult := do
    match linkEdge? (svpForce address e) with^, 'force');

open my $out, '>:raw', $path or die "$path: $!";
print $out $t;
close $out;
print "patched $path\n";
