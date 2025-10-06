include "model.dfy"

module Lemmas {
    import opened Model

    lemma NegativeTimeUntilTriggerSleepThenZeroTriggerSleepRemaining(s: State)
    //requires lastTrigger == lastTriggerSleepTime(s, getHighestTimestep(s.pending.Keys))
    ensures timeUntilNextTriggerSleep(s, s.time) < 0 ==> remainingTriggerSleeps(s, s.time, lastTriggerSleepTime(s, getHighestTimestep(s.pending.Keys))) == 0
    {
        var tunts := timeUntilNextTriggerSleep(s, s.time);
        assert tunts < 0 ==> forall i :: s.time <= i <= getHighestTimestep(s.pending.Keys) ==> !(hasTriggerSleep(s.pending[i][..]));

    }

}