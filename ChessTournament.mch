/* ChessTournament
 * 6SENG005W Formal Methods - Coursework 2026/27
 */
MACHINE
    ChessTournament


SETS
    /* The 12 players, listed in decreasing order of ability */
    PLAYER = { Alice, Bob, Christine, Dennis, Eloise, Frank, Gabrielle, Hugo, Ida, John, Kate, Louis } ;

    TEAM = { red, blue, green } ;

    PHASE = { teamSelection, matchSetup, gamePlay } ;

    /* Messages reported by the operations */
    REPORT = {
        success,
        teamsCompleted,
        /* setPlayers errors */
        error_notTeamSelectionPhase,
        error_teamAlreadyHasPlayers,
        error_notExactlyFourPlayers,
        error_playerAlreadyInTeam,
        
        /* setupMatch / undo / proceed errors */
        error_notMatchSetupPhase,
        error_matchAlreadyScheduled,
        error_playersInSameTeam,
        error_playerHasSixMatches,
        error_teamsHaveTwelveMatches,
        error_noMatchesScheduled,
        error_playersNeedSixMatches,
        error_teamsNeedTwelveMatches,
        
        /* nextGame / restart errors */
        error_notGamePlayPhase,
        error_noGamesLeft,
        error_gamesStillScheduled
    }

CONSTANTS
    
    ranking,                
    strongerThan,            /* p1 |-> p2 means p1 is stronger than p2     */
    TEAM_SIZE,               /* players per team                           */
    MAX_PLAYER_MATCHES,      /* matches per player                         */
    MAX_TEAM_PAIR_MATCHES    /* matches between each pair of teams         */

PROPERTIES
    
    TEAM_SIZE = 4 &
    MAX_PLAYER_MATCHES = 6 &
    MAX_TEAM_PAIR_MATCHES = 12 &

    /* Each player has a unique rank from 1 (strongest) to 12 (weakest) */
    ranking : PLAYER >->> 1..card(PLAYER) &
    ranking = { Alice |-> 1, Bob |-> 2, Christine |-> 3, Dennis |-> 4,
                Eloise |-> 5, Frank |-> 6, Gabrielle |-> 7, Hugo |-> 8,
                Ida |-> 9, John |-> 10, Kate |-> 11, Louis |-> 12 } &

    strongerThan : PLAYER <-> PLAYER &
    strongerThan = { p1, p2 | p1 : PLAYER & p2 : PLAYER & ranking(p1) < ranking(p2) }

DEFINITIONS
    
    membersOf(tt) == teamOf~[{tt}] ;
    opponents(pp) == (ran(matches))[{pp}] \/ (ran(matches))~[{pp}] ;
    matchCount(pp) == card(opponents(pp)) ;

    /* Number of matches scheduled between teams t1 and t2 */
    teamMatchCount(t1, t2) ==
        card( ran(matches) /\ ( (membersOf(t1) * membersOf(t2)) \/
                                (membersOf(t2) * membersOf(t1)) ) ) ;

    playerAt(nn)  == ranking~(nn) ;
    teamCode(tt)  == ({ red |-> 1, blue |-> 2, green |-> 3 })(tt) ;
    phaseImg(ph)  == ({ teamSelection |-> 15, matchSetup |-> 16, gamePlay |-> 17 })(ph) ;
    teamBanner(tt) == (17 + teamCode(tt)) ;
    numImg(nn)    == (30 + nn) ;
    
    /* name tile of the player with rank nn : without a team / with team tt */
    nameImg(nn)        == (70 + 4 * (nn - 1)) ;
    headImg(nn)        == (120 + 4 * (nn - 1)) ;
    
    rankOfImg(ii)      == ((ii - 70) / 4 + 1) ;
    
    /* the two players of the board square in line rr, column cc */
    rowPlayer(rr)      == playerAt(rr - 2) ;
    colPlayer(cc)      == playerAt(cc - 1) ;

    nextTile(ii, who) ==
    
        ( ii : 70..117 & playerAt(rankOfImg(ii)) : who &
          (ii - 70) mod 4 : ({ red |-> 1, blue |-> 2, green |-> 3 })[teamOf[{playerAt(rankOfImg(ii))}]] ) ;

    teamLine(tt, line) ==
    
        { rr, cc, ii | rr = line & cc = 1 & ii = teamBanner(tt) } \/
        { rr, cc, ii | rr = line & ii : 70..117 & (ii - 70) mod 4 = teamCode(tt) &
                       playerAt(rankOfImg(ii)) : membersOf(tt) &
                       cc = 1 + card(membersOf(tt) /\ ranking~[1..rankOfImg(ii)]) } \/
        { rr, cc, ii | rr = line & cc : 2..5 & cc > 1 + card(membersOf(tt)) & ii = 21 } \/
        { rr, cc, ii | rr = line & cc = 6 & ii = numImg(teamScore(tt)) } ;

    ANIMATION_FUNCTION ==
    
        { rr, cc, ii | rr : 3..14 & cc : 2..13 & ii = (rr + cc) mod 2 } <+
        { rr, cc, ii | rr : 3..14 & cc : 2..13 &
                    (rowPlayer(rr) |-> colPlayer(cc)) : (ran(matches) \/ (ran(matches))~) &
                    ii = 2 + (rr + cc) mod 2 } <+
        { rr, cc, ii | rr : 3..14 & cc : 2..13 &
                    (rowPlayer(rr) |-> colPlayer(cc)) : results & ii = 4 + (rr + cc) mod 2 } <+
        { rr, cc, ii | rr : 3..14 & cc : 2..13 &
                    (colPlayer(cc) |-> rowPlayer(rr)) : results & ii = 6 + (rr + cc) mod 2 } <+
        { rr, cc, ii | rr : 3..14 & cc = rr - 1 & ii = 8 } <+
        { rr, cc, ii | rr : 3..14 & cc : 2..13 &
                    rowPlayer(rr) : dom(teamOf) & colPlayer(cc) : dom(teamOf) &
                    teamOf(rowPlayer(rr)) = teamOf(colPlayer(cc)) &
                    ii = 8 + teamCode(teamOf(rowPlayer(rr))) } ;

    ANIMATION_FUNCTION1 ==
    
        { rr, cc, ii | rr = 1 & cc = 1 & ii = phaseImg(phase) } \/
        { rr, cc, ii | rr = 1 & cc = 2 & ii = 25 } \/
        { rr, cc, ii | rr = 1 & cc = 3 & ii = numImg(size(matches)) } \/
        { rr, cc, ii | rr = 2 & cc = 1 & ii = 12 } \/
        { rr, cc, ii | rr = 2 & cc : 2..13 & colPlayer(cc) /: dom(teamOf) & ii = headImg(cc - 1) } \/
        { rr, cc, ii | rr = 2 & cc : 2..13 & colPlayer(cc) : dom(teamOf) &
                    ii = headImg(cc - 1) + teamCode(teamOf(colPlayer(cc))) } \/
        { rr, cc, ii | rr = 2 & cc = 14 & ii = 13 } \/
        { rr, cc, ii | rr : 3..14 & cc = 1 & rowPlayer(rr) /: dom(teamOf) & ii = nameImg(rr - 2) } \/
        { rr, cc, ii | rr : 3..14 & cc = 1 & rowPlayer(rr) : dom(teamOf) &
                    ii = nameImg(rr - 2) + teamCode(teamOf(rowPlayer(rr))) } \/
        { rr, cc, ii | rr : 3..14 & cc = 14 & ii = numImg(playerScore(rowPlayer(rr))) } \/
        { rr, cc, ii | rr = 15 & cc = 1 & ii = 26 } \/
        { rr, cc, ii | rr = 16 & cc = 1 & not(phase = gamePlay & matches /= []) & ii = 24 } \/
        { rr, cc, ii | rr = 16 & cc = 1 & phase = gamePlay & matches /= [] & ii = 22 } \/
        { rr, cc, ii | rr = 16 & cc = 2 & nextTile(ii, dom(ran({1} <| matches))) } \/
        { rr, cc, ii | rr = 16 & cc = 3 & phase = gamePlay & matches /= [] & ii = 23 } \/
        { rr, cc, ii | rr = 16 & cc = 4 & nextTile(ii, ran(ran({1} <| matches))) } \/
        teamLine(red, 17) \/ teamLine(blue, 18) \/ teamLine(green, 19) ;

    ANIMATION_IMG0 == "chess_images/sq_light.png" ;
    ANIMATION_IMG1 == "chess_images/sq_dark.png" ;
    ANIMATION_IMG2 == "chess_images/sched_light.png" ;
    ANIMATION_IMG3 == "chess_images/sched_dark.png" ;
    ANIMATION_IMG4 == "chess_images/won_light.png" ;
    ANIMATION_IMG5 == "chess_images/won_dark.png" ;
    ANIMATION_IMG6 == "chess_images/lost_light.png" ;
    ANIMATION_IMG7 == "chess_images/lost_dark.png" ;
    ANIMATION_IMG8 == "chess_images/blocked.png" ;
    ANIMATION_IMG9 == "chess_images/same_red.png" ;
    ANIMATION_IMG10 == "chess_images/same_blue.png" ;
    ANIMATION_IMG11 == "chess_images/same_green.png" ;
    ANIMATION_IMG12 == "chess_images/corner.png" ;
    ANIMATION_IMG13 == "chess_images/points_head.png" ;
    ANIMATION_IMG14 == "chess_images/spacer.png" ;
    ANIMATION_IMG15 == "chess_images/phase_teamSelection.png" ;
    ANIMATION_IMG16 == "chess_images/phase_matchSetup.png" ;
    ANIMATION_IMG17 == "chess_images/phase_gamePlay.png" ;
    ANIMATION_IMG18 == "chess_images/team_red.png" ;
    ANIMATION_IMG19 == "chess_images/team_blue.png" ;
    ANIMATION_IMG20 == "chess_images/team_green.png" ;
    ANIMATION_IMG21 == "chess_images/slot_empty.png" ;
    ANIMATION_IMG22 == "chess_images/label_next.png" ;
    ANIMATION_IMG23 == "chess_images/vs.png" ;
    ANIMATION_IMG24 == "chess_images/filler.png" ;
    ANIMATION_IMG25 == "chess_images/label_matches.png" ;
    ANIMATION_IMG26 == "chess_images/legend.png" ;
    ANIMATION_IMG30 == "chess_images/num_0.png" ;
    ANIMATION_IMG31 == "chess_images/num_1.png" ;
    ANIMATION_IMG32 == "chess_images/num_2.png" ;
    ANIMATION_IMG33 == "chess_images/num_3.png" ;
    ANIMATION_IMG34 == "chess_images/num_4.png" ;
    ANIMATION_IMG35 == "chess_images/num_5.png" ;
    ANIMATION_IMG36 == "chess_images/num_6.png" ;
    ANIMATION_IMG37 == "chess_images/num_7.png" ;
    ANIMATION_IMG38 == "chess_images/num_8.png" ;
    ANIMATION_IMG39 == "chess_images/num_9.png" ;
    ANIMATION_IMG40 == "chess_images/num_10.png" ;
    ANIMATION_IMG41 == "chess_images/num_11.png" ;
    ANIMATION_IMG42 == "chess_images/num_12.png" ;
    ANIMATION_IMG43 == "chess_images/num_13.png" ;
    ANIMATION_IMG44 == "chess_images/num_14.png" ;
    ANIMATION_IMG45 == "chess_images/num_15.png" ;
    ANIMATION_IMG46 == "chess_images/num_16.png" ;
    ANIMATION_IMG47 == "chess_images/num_17.png" ;
    ANIMATION_IMG48 == "chess_images/num_18.png" ;
    ANIMATION_IMG49 == "chess_images/num_19.png" ;
    ANIMATION_IMG50 == "chess_images/num_20.png" ;
    ANIMATION_IMG51 == "chess_images/num_21.png" ;
    ANIMATION_IMG52 == "chess_images/num_22.png" ;
    ANIMATION_IMG53 == "chess_images/num_23.png" ;
    ANIMATION_IMG54 == "chess_images/num_24.png" ;
    ANIMATION_IMG55 == "chess_images/num_25.png" ;
    ANIMATION_IMG56 == "chess_images/num_26.png" ;
    ANIMATION_IMG57 == "chess_images/num_27.png" ;
    ANIMATION_IMG58 == "chess_images/num_28.png" ;
    ANIMATION_IMG59 == "chess_images/num_29.png" ;
    ANIMATION_IMG60 == "chess_images/num_30.png" ;
    ANIMATION_IMG61 == "chess_images/num_31.png" ;
    ANIMATION_IMG62 == "chess_images/num_32.png" ;
    ANIMATION_IMG63 == "chess_images/num_33.png" ;
    ANIMATION_IMG64 == "chess_images/num_34.png" ;
    ANIMATION_IMG65 == "chess_images/num_35.png" ;
    ANIMATION_IMG66 == "chess_images/num_36.png" ;
    ANIMATION_IMG70 == "chess_images/name_01_0.png" ;
    ANIMATION_IMG71 == "chess_images/name_01_1.png" ;
    ANIMATION_IMG72 == "chess_images/name_01_2.png" ;
    ANIMATION_IMG73 == "chess_images/name_01_3.png" ;
    ANIMATION_IMG74 == "chess_images/name_02_0.png" ;
    ANIMATION_IMG75 == "chess_images/name_02_1.png" ;
    ANIMATION_IMG76 == "chess_images/name_02_2.png" ;
    ANIMATION_IMG77 == "chess_images/name_02_3.png" ;
    ANIMATION_IMG78 == "chess_images/name_03_0.png" ;
    ANIMATION_IMG79 == "chess_images/name_03_1.png" ;
    ANIMATION_IMG80 == "chess_images/name_03_2.png" ;
    ANIMATION_IMG81 == "chess_images/name_03_3.png" ;
    ANIMATION_IMG82 == "chess_images/name_04_0.png" ;
    ANIMATION_IMG83 == "chess_images/name_04_1.png" ;
    ANIMATION_IMG84 == "chess_images/name_04_2.png" ;
    ANIMATION_IMG85 == "chess_images/name_04_3.png" ;
    ANIMATION_IMG86 == "chess_images/name_05_0.png" ;
    ANIMATION_IMG87 == "chess_images/name_05_1.png" ;
    ANIMATION_IMG88 == "chess_images/name_05_2.png" ;
    ANIMATION_IMG89 == "chess_images/name_05_3.png" ;
    ANIMATION_IMG90 == "chess_images/name_06_0.png" ;
    ANIMATION_IMG91 == "chess_images/name_06_1.png" ;
    ANIMATION_IMG92 == "chess_images/name_06_2.png" ;
    ANIMATION_IMG93 == "chess_images/name_06_3.png" ;
    ANIMATION_IMG94 == "chess_images/name_07_0.png" ;
    ANIMATION_IMG95 == "chess_images/name_07_1.png" ;
    ANIMATION_IMG96 == "chess_images/name_07_2.png" ;
    ANIMATION_IMG97 == "chess_images/name_07_3.png" ;
    ANIMATION_IMG98 == "chess_images/name_08_0.png" ;
    ANIMATION_IMG99 == "chess_images/name_08_1.png" ;
    ANIMATION_IMG100 == "chess_images/name_08_2.png" ;
    ANIMATION_IMG101 == "chess_images/name_08_3.png" ;
    ANIMATION_IMG102 == "chess_images/name_09_0.png" ;
    ANIMATION_IMG103 == "chess_images/name_09_1.png" ;
    ANIMATION_IMG104 == "chess_images/name_09_2.png" ;
    ANIMATION_IMG105 == "chess_images/name_09_3.png" ;
    ANIMATION_IMG106 == "chess_images/name_10_0.png" ;
    ANIMATION_IMG107 == "chess_images/name_10_1.png" ;
    ANIMATION_IMG108 == "chess_images/name_10_2.png" ;
    ANIMATION_IMG109 == "chess_images/name_10_3.png" ;
    ANIMATION_IMG110 == "chess_images/name_11_0.png" ;
    ANIMATION_IMG111 == "chess_images/name_11_1.png" ;
    ANIMATION_IMG112 == "chess_images/name_11_2.png" ;
    ANIMATION_IMG113 == "chess_images/name_11_3.png" ;
    ANIMATION_IMG114 == "chess_images/name_12_0.png" ;
    ANIMATION_IMG115 == "chess_images/name_12_1.png" ;
    ANIMATION_IMG116 == "chess_images/name_12_2.png" ;
    ANIMATION_IMG117 == "chess_images/name_12_3.png" ;
    ANIMATION_IMG120 == "chess_images/head_01_0.png" ;
    ANIMATION_IMG121 == "chess_images/head_01_1.png" ;
    ANIMATION_IMG122 == "chess_images/head_01_2.png" ;
    ANIMATION_IMG123 == "chess_images/head_01_3.png" ;
    ANIMATION_IMG124 == "chess_images/head_02_0.png" ;
    ANIMATION_IMG125 == "chess_images/head_02_1.png" ;
    ANIMATION_IMG126 == "chess_images/head_02_2.png" ;
    ANIMATION_IMG127 == "chess_images/head_02_3.png" ;
    ANIMATION_IMG128 == "chess_images/head_03_0.png" ;
    ANIMATION_IMG129 == "chess_images/head_03_1.png" ;
    ANIMATION_IMG130 == "chess_images/head_03_2.png" ;
    ANIMATION_IMG131 == "chess_images/head_03_3.png" ;
    ANIMATION_IMG132 == "chess_images/head_04_0.png" ;
    ANIMATION_IMG133 == "chess_images/head_04_1.png" ;
    ANIMATION_IMG134 == "chess_images/head_04_2.png" ;
    ANIMATION_IMG135 == "chess_images/head_04_3.png" ;
    ANIMATION_IMG136 == "chess_images/head_05_0.png" ;
    ANIMATION_IMG137 == "chess_images/head_05_1.png" ;
    ANIMATION_IMG138 == "chess_images/head_05_2.png" ;
    ANIMATION_IMG139 == "chess_images/head_05_3.png" ;
    ANIMATION_IMG140 == "chess_images/head_06_0.png" ;
    ANIMATION_IMG141 == "chess_images/head_06_1.png" ;
    ANIMATION_IMG142 == "chess_images/head_06_2.png" ;
    ANIMATION_IMG143 == "chess_images/head_06_3.png" ;
    ANIMATION_IMG144 == "chess_images/head_07_0.png" ;
    ANIMATION_IMG145 == "chess_images/head_07_1.png" ;
    ANIMATION_IMG146 == "chess_images/head_07_2.png" ;
    ANIMATION_IMG147 == "chess_images/head_07_3.png" ;
    ANIMATION_IMG148 == "chess_images/head_08_0.png" ;
    ANIMATION_IMG149 == "chess_images/head_08_1.png" ;
    ANIMATION_IMG150 == "chess_images/head_08_2.png" ;
    ANIMATION_IMG151 == "chess_images/head_08_3.png" ;
    ANIMATION_IMG152 == "chess_images/head_09_0.png" ;
    ANIMATION_IMG153 == "chess_images/head_09_1.png" ;
    ANIMATION_IMG154 == "chess_images/head_09_2.png" ;
    ANIMATION_IMG155 == "chess_images/head_09_3.png" ;
    ANIMATION_IMG156 == "chess_images/head_10_0.png" ;
    ANIMATION_IMG157 == "chess_images/head_10_1.png" ;
    ANIMATION_IMG158 == "chess_images/head_10_2.png" ;
    ANIMATION_IMG159 == "chess_images/head_10_3.png" ;
    ANIMATION_IMG160 == "chess_images/head_11_0.png" ;
    ANIMATION_IMG161 == "chess_images/head_11_1.png" ;
    ANIMATION_IMG162 == "chess_images/head_11_2.png" ;
    ANIMATION_IMG163 == "chess_images/head_11_3.png" ;
    ANIMATION_IMG164 == "chess_images/head_12_0.png" ;
    ANIMATION_IMG165 == "chess_images/head_12_1.png" ;
    ANIMATION_IMG166 == "chess_images/head_12_2.png" ;
    ANIMATION_IMG167 == "chess_images/head_12_3.png"

VARIABLES
    phase,          /* current phase of the tournament                 */
    teamOf,         /* the team each selected player belongs to        */
    matches,        /* scheduled matches, in the order they were added */
    playerScore,    /* score of each player                            */
    teamScore,      /* score of each team                              */
    results         /* games played this round: winner |-> loser       */

INVARIANT
    
    phase : PHASE &

    /* Each player is in at most one team, each team has up to 4 players */
    teamOf : PLAYER +-> TEAM &
    !tt.(tt : TEAM => card(membersOf(tt)) <= TEAM_SIZE) &

    /* Matches are kept in scheduling order, with no repeated entries */
    matches : iseq(PLAYER * PLAYER) &
    ran(matches) <: dom(teamOf) * dom(teamOf) &
    ran(matches) /\ (teamOf ; teamOf~) = {} &
    ran(matches) /\ (ran(matches))~ = {} &
    !pp.(pp : PLAYER => matchCount(pp) <= MAX_PLAYER_MATCHES) &
    !(t1, t2).(t1 : TEAM & t2 : TEAM & t1 /= t2 =>
               teamMatchCount(t1, t2) <= MAX_TEAM_PAIR_MATCHES) &

    playerScore : PLAYER --> 0..MAX_PLAYER_MATCHES &
    teamScore : TEAM --> 0..(2 * MAX_TEAM_PAIR_MATCHES) &
    !tt.(tt : TEAM => teamScore(tt) = SIGMA(pp).(pp : membersOf(tt) | playerScore(pp))) &

    (phase = teamSelection => (matches = [] & ran(playerScore) = {0})) &
    (phase /= teamSelection => dom(teamOf) = PLAYER) &

    /* Played games: the stronger player always wins, a played game is no longer scheduled, and games are only played in game play */
    results <: strongerThan &
    results /\ ran(matches) = {} & results~ /\ ran(matches) = {} &
    (phase /= gamePlay => results = {})

INITIALISATION
    
    phase       := teamSelection ||
    teamOf      := {} ||
    matches     := [] ||
    playerScore := PLAYER * {0} ||
    teamScore   := TEAM * {0} ||
    results     := {}

OPERATIONS

    /* Adds the four given players to an empty team.Completing the second team puts the remaining four players into the last empty team and moves on to match setup. */
    report <-- setPlayers(team, members) =
    PRE
        team : TEAM &
        members : POW(PLAYER)
    THEN
        IF phase /= teamSelection THEN
            report := error_notTeamSelectionPhase
        ELSIF membersOf(team) /= {} THEN
            report := error_teamAlreadyHasPlayers
        ELSIF card(members) /= TEAM_SIZE THEN
            report := error_notExactlyFourPlayers
        ELSIF members /\ dom(teamOf) /= {} THEN
            report := error_playerAlreadyInTeam
        ELSIF card(dom(teamOf)) = TEAM_SIZE THEN
            /* second team completed: fill the last team automatically */
            teamOf := teamOf \/ (members * {team})
                             \/ ( (PLAYER - (dom(teamOf) \/ members)) *
                                  (TEAM - (ran(teamOf) \/ {team})) ) ||
            phase  := matchSetup ||
            report := teamsCompleted
        ELSE
            teamOf := teamOf \/ (members * {team}) ||
            report := success
        END
    END ;


    /* Schedules a match between the given pair of players */
    report <-- setupMatch(players) =
    PRE
        players : PLAYER * PLAYER
    THEN
        LET p1, p2 BE
            p1 = prj1(PLAYER, PLAYER)(players) &
            p2 = prj2(PLAYER, PLAYER)(players)
        IN
            IF phase /= matchSetup THEN
                report := error_notMatchSetupPhase
            ELSIF players : ran(matches) or players : (ran(matches))~ THEN
                report := error_matchAlreadyScheduled
            ELSIF teamOf(p1) = teamOf(p2) THEN
                report := error_playersInSameTeam
            ELSIF matchCount(p1) >= MAX_PLAYER_MATCHES or
                  matchCount(p2) >= MAX_PLAYER_MATCHES THEN
                report := error_playerHasSixMatches
            ELSIF teamMatchCount(teamOf(p1), teamOf(p2)) >= MAX_TEAM_PAIR_MATCHES THEN
                report := error_teamsHaveTwelveMatches
            ELSE
                matches := matches <- players ||
                report  := success
            END
        END
    END ;


    /* Removes the most recently scheduled match */
    report <-- undo =
    BEGIN
        IF phase /= matchSetup THEN
            report := error_notMatchSetupPhase
        ELSIF matches = [] THEN
            report := error_noMatchesScheduled
        ELSE
            matches := front(matches) ||
            report  := success
        END
    END ;


    /* Enters the game play phase once the schedule is complete */
    report <-- proceed =
    BEGIN
        IF phase /= matchSetup THEN
            report := error_notMatchSetupPhase
        ELSIF #pp.(pp : PLAYER & matchCount(pp) /= MAX_PLAYER_MATCHES) THEN
            report := error_playersNeedSixMatches
        ELSIF #(t1, t2).(t1 : TEAM & t2 : TEAM & t1 /= t2 &
                         teamMatchCount(t1, t2) /= MAX_TEAM_PAIR_MATCHES) THEN
            report := error_teamsNeedTwelveMatches
        ELSE
            phase  := gamePlay ||
            report := success
        END
    END ;


    /* Plays the first scheduled game: the more skilled player wins */
    report <-- nextGame =
    BEGIN
        IF phase /= gamePlay THEN
            report := error_notGamePlayPhase
        ELSIF matches = [] THEN
            report := error_noGamesLeft
        ELSE
            ANY winner, loser WHERE
                winner : PLAYER & loser : PLAYER &
                { winner, loser } = { prj1(PLAYER, PLAYER)(first(matches)),
                                      prj2(PLAYER, PLAYER)(first(matches)) } &
                (winner |-> loser) : strongerThan
            THEN
                playerScore(winner)       := playerScore(winner) + 1 ||
                teamScore(teamOf(winner)) := teamScore(teamOf(winner)) + 1 ||
                results := results \/ { winner |-> loser } ||
                matches := tail(matches) ||
                report  := success
            END
        END
    END ;


    /* Starts over from team selection, resetting teams and scores */
    report <-- restart =
    BEGIN
        IF phase /= gamePlay THEN
            report := error_notGamePlayPhase
        ELSIF matches /= [] THEN
            report := error_gamesStillScheduled
        ELSE
            phase       := teamSelection ||
            teamOf      := {} ||
            playerScore := PLAYER * {0} ||
            teamScore   := TEAM * {0} ||
            results     := {} ||
            report      := success
        END
    END ;


    /* Reports the current score of every player in the given team */
    scores <-- playerScores(team) =
    PRE
        team : TEAM
    THEN
        scores := membersOf(team) <| playerScore
    END

END
