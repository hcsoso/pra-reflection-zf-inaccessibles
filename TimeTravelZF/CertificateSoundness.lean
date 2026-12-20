import TimeTravelZF.CertificateEquationCheck

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Base
open PRLogic Program Stopping Coding Scan.MP

def tests : Nat → P
  | 0 => premiseTest
  | 1 => introTest
  | 2 => mpTest
  | 3 => fstTest
  | 4 => sndTest
  | 5 => allTest
  | 6 => applyTest
  | 7 => caseTest
  | 8 => Equations.test
  | 9 => absurdTest
  | 10 => peirceTest
  | 11 => andTest
  | 12 => packTest
  | 13 => reflTest
  | 14 => substPrograms.replaceTest
  | 15 => notZeroTest
  | 16 => injectiveTest
  | 17 => substPrograms.inductionTest
  | _ => .zero 2

def proofStep := algorithm tests

theorem validRules (i : Nat) (h : i < 18) : Safe i (tests i) := by
  by_cases h0 : i = 0
  · subst i; exact safePremise
  by_cases h1 : i = 1
  · subst i; exact safeIntro
  by_cases h2 : i = 2
  · subst i; exact safeMP
  by_cases h3 : i = 3
  · subst i; exact safeFst
  by_cases h4 : i = 4
  · subst i; exact safeSnd
  by_cases h5 : i = 5
  · subst i; exact safeAll
  by_cases h6 : i = 6
  · subst i; exact safeApply
  by_cases h7 : i = 7
  · subst i; exact safeCase
  by_cases h8 : i = 8
  · subst i; exact Equations.safe
  by_cases h9 : i = 9
  · subst i; exact safeAbsurd
  by_cases h10 : i = 10
  · subst i; exact safePeirce
  by_cases h11 : i = 11
  · subst i; exact safeAnd
  by_cases h12 : i = 12
  · subst i; exact safePack
  by_cases h13 : i = 13
  · subst i; exact safeRefl
  by_cases h14 : i = 14
  · subst i; exact substPrograms.safeReplace
  by_cases h15 : i = 15
  · subst i; exact safeNotZero
  by_cases h16 : i = 16
  · subst i; exact safeInj
  by_cases h17 : i = 17
  · subst i; exact substPrograms.safeInduction
  omega

theorem proofSound : sound proofStep := localSound validRules

end TimeTravelZF.Arithmetic.Certificate.Base