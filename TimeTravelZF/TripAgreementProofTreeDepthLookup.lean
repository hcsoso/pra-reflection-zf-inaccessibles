import TimeTravelZF.TripAgreementProofTreeStoreGrowth

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}

def site (e : Key) := e.2.foldl Library.advance (startAt e.1)

def fits (x d : Term n) (e : Key) :=
  Formula.conj (.eq x (Library.address e)) (Internal.lower d (.numeral (site e).objs))

def test (e : Key) : Program 3 :=
  let o := constNat 3 (site e).objs
  let d : Program 3 := .proj 1
  Internal.gate current (location e) (Internal.gate (add.apply₂ o (Program.sub.apply₂ d o)) d (constNat 3 1))

def testEq (x d g : Term n) (e : Key) :
    Tests Δ (input x d g) (test e) (fits x d e) := by
  let ys := input x d g
  have len : Proof Δ (.eq (.app (.proj 1) ys) d) := .equation (.proj 1 ys)
  have o := numeralEquation (Δ := Δ) ys (site e).objs
  have sum := binaryComp .add _ _ ys o (binaryComp .sub _ _ ys len o)
  refine guardTest (currentEq x d g) (locationEq e ys) ?_
  exact ⟨fun h => gateIntro sum len h (oneEq _),
    fun h => .conjLeft (gateElim sum len h)⟩

def lookup : List Key → Program 3
  | [] => .zero 3
  | e :: es => eitherP (test e) (lookup es)

def accept (es : List Key) (e : Key) (g : Term n) (mem : e ∈ es)
    (ok : Proof Δ (fits x d e)) : Proof Δ (.eq (.ternary (lookup es) x d g) .one) := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    refine (branchEq _ _ _ _ _).eqTrans ?_
    if same : e = a then
      subst a
      exact firstChoice _ ((testEq _ _ _ _).intro ok)
    else
      exact secondChoice _ (accept es e g ((List.mem_cons.mp mem).resolve_left same) ok)
termination_by structural es

def eliminate {Δ : List (Formula n)} (es : List Key)
    (ok : Proof Δ (.eq (.ternary (lookup es) x d g) .one))
    (step : ∀ e ∈ es, Proof Δ (.imp (fits x d e) R)) : Proof Δ R := by
  match es with
  | [] => exact .absurd (.impElim (.succNotZero .zero) (ok.symmEq.eqTrans (.equation (.zero _))))
  | e :: es =>
    refine chooseCases ((branchEq (test e) (lookup es) x d g).symmEq.eqTrans ok) ?_ ?_
    · exact .impIntro (.impElim (PRA.under _ (step e (List.mem_cons_self ..)))
        ((testEq x d g e).elim assumeEq))
    · exact .impIntro (eliminate es assumeEq (fun a ha =>
        PRA.under _ (step a (List.mem_cons_of_mem e ha))))
termination_by structural es
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
