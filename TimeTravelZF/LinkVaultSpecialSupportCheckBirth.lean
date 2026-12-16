import TimeTravelZF.LinkVaultSpecialSupportCheckFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
namespace Special
variable {frame deps kind key : Term n}
namespace Support
open Birth
namespace Check
def insertionRead (w c : Term n) (tag : Nat)
    (info : Proof Δ (stored N g u (plus (count s) .one) (plus (clock s) .one) .zero
      (insertionPage N s x)))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    Proof Δ (demandAt N g u (frameAt w (count s) (clock s) c tag 1) .zero) := by
  refine refit (savedRep _ _ _ _).symmEq (savedKey _ _ _ _).symmEq (.refl _)
    (canonical (.conjIntro info (.conjIntro (insertionRoom N x room) ?_)))
  exact .impIntro (.absurd (.impElim (.succNotZero .zero) (Proof.symmEq assumeEq)))

def collectionRead (w a c : Term n)
    (info : Proof Δ (stored N g u (plus (count s) (.numeral 5)) (plus (clock s) (.numeral 5))
      .one (collectionPage N s x)))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (earlyArg : Proof Δ (Internal.lower (count s) (inc (Env.get (Env.obj w) a)))) :
    Proof Δ (demandAt N g u (frameAt w (count s) (clock s) (pair a c) 5 5) .one) := by
  have prev := predecessor (Δ := Δ) N s x
  exact refit (savedRep _ _ _ _).symmEq (savedKey _ _ _ _).symmEq (savedChoice _ _ _ _ _).symmEq
    (canonical (.conjIntro info (.conjIntro (collectionRoom N x room)
      (.impIntro (PRA.under _ (.conjIntro prev (.conjIntro (beforeRoof earlyArg)
        (oldEdge N x earlyArg))))))))

def record (f : Term n) (old : Proof Δ (valid N s log))
    (h : Proof Δ (condition N (fst (post N s x .zero)) (marked N s x) .zero w)) :
    Proof Δ (valid N (post N s x .zero) (Mixed.after N s x log f w)) :=
  Entries.append (draw x (.numeral 2) old) (encode _ _ _ _ _ _ _ _ _ h)

def cut (g pc w xs a refs : Term n) (old : Proof Δ (valid N s log))
    (ok : Proof Δ (provesAt Library.rule l (push f ctx))) :
    Proof Δ (valid N (Exit.dst N s g) (Links.add N s g f ctx pc w xs l a refs log)) :=
  Entries.append (draw (index s g) (.numeral 2) old)
    (encode _ _ _ _ _ _ _ _ _ (ordinary _ _ _ _ (Special.checked ok)))

def insertionLog (x y w c f h : Term n) (old : Proof Δ (valid N s log))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3))) :
    let u := post N s x .zero
    let v := post N u y .zero
    let first := Mixed.after N u y log f (frameAt w (count s) (clock s) c 3 1)
    let second := Mixed.after N v y first h (frameAt w (count s) (clock s) c 4 1)
    Proof Δ (valid N (post N v y .zero) second) := by
  have ev := Support.insertion (Δ := Δ) N s x
  have one := left (insertionRead w c 3 (ev.save y) room) (savedTag _ _ _ _ _)
  have two := right (insertionRead w c 4 ((ev.draw y (.numeral 2)).save y) room) (savedTag _ _ _ _ _)
  exact record h (record f (draw x (.numeral 2) old) one) two

def collectionLog (x w a c f : Term n) (old : Proof Δ (valid N s log))
    (room : Proof Δ (Internal.lower (Birth.amount s) (.numeral 3)))
    (earlyArg : Proof Δ (Internal.lower (count s) (inc (Env.get (Env.obj w) a)))) :
    let u := output N s x (.numeral 4)
    let fr := frameAt w (count s) (clock s) (pair a c) 5 5
    Proof Δ (valid N (post N u x .zero) (Mixed.after N u x log f fr)) :=
  record f (draw x (.numeral 4) old)
    (collect (collectionRead w a c ((Support.collection N s x).save x) room earlyArg)
      (savedTag _ _ _ _ _))
end Check
end Support
end Special
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
